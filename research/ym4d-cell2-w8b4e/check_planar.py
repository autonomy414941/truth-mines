"""Two-normal translation, logarithmic obstruction and planar path tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import pi,log
import numpy as np

def require(x,*msg):
    if not x:
        raise ArithmeticError(msg)

def geometry(m,l,fixed,tied):
    count=Counter()
    n=0
    for a in range(m):
        for c in ([a] if tied else range(m)):
            for h in ([l//2] if fixed else range(1,l)):
                axial=[(x,a if x<h else c,0) for x in range(l)]
                cross=[(h,j,1) for j in range(min(a,c),max(a,c))]
                require(len(set(axial+cross))==l+abs(a-c))
                count.update(axial+cross)
                n+=1
    return Q(max(count.values()),n),Q(sum(a*a for a in count.values()),n*n)

def loads():
    for m in (2,3,4,8,10,17):
        for l in (m,2*m-1):
            for tied in (True,False):
                peak,overlap=geometry(m,l,False,tied)
                require(peak<=Q(2,m) and overlap<=6)
        a,b=geometry(m,m,False,False)
        c,d=geometry(m,m,True,False)
        require(d-1==Q(2*(m**4-1),15*m**3))
        require(b-1==(d-1)/(m-1))
        if m>=4:
            require(c>Q(1,m))
        print("m",m,"overlap",b,"fixed turn",d)

def wave(p,h):
    return 4*np.sin(h*p/2)**2

def box(p,r):
    return (np.sinc(p*r/(2*pi))/np.sinc(p/(2*pi)))**2

def scan():
    rng=np.random.default_rng(761)
    cases=0
    for L in (2,3,4,7,8,15,16,28,31,32,48,64,128,257,2**20,2**24+13):
        R=1<<(L.bit_length()-1)
        scales=2.**rng.uniform(-np.log2(L)-11,np.log2(pi),10000)
        p=rng.uniform(-1,1,len(scales))*scales
        q=rng.uniform(-1,1,len(scales))*scales
        # Explicit boundary and low-frequency points.
        pts=np.array([0.,1.,.5,1/R,.5/R,pi,-pi,2*pi/L,1.e-9/L])
        p=np.r_[p,pts,np.zeros_like(pts)]
        q=np.r_[q,np.zeros_like(pts),pts]
        f=np.maximum(abs(p),abs(q))
        rhs=np.zeros_like(f)
        r=1
        while r<=R:
            horiz=wave(p,r)*box(q,r)
            vert=wave(q,r)*box(p,r)
            rhs+=horiz+vert
            if r==1:
                high=f>=.5
            else:
                high=(.5/r<=f)&(f<=1/r)
            require(np.all((horiz+vert)[high]>=1/(4*pi*pi)-1.e-12))
            r*=2
        for h in [1,L//2,R]:
            require(np.all(wave(p,h)<=16*pi*pi*rhs+1.e-14))
            cases+=len(f)
    print(cases,"two-normal dyadic multiplier tests passed")

def massive_free_field():
    # A single random frequency with probabilities proportional to this
    # spectrum and an independent uniform phase gives a bounded complex
    # signal of modulus one. Work out the moments without sampling.
    for L in (8,16,32,64,128,256,512,1024):
        p=2*pi*np.arange(L)/L
        a=wave(p,1)
        rho=1/(1+L*L*(a[:,None]+a[None,:]))
        M=np.sum(rho)
        mu=rho/M
        for h in [1,2,3,4,L//2,L-1,L]:
            # Parseval with the best tangential combination. The equality
            # test is diagonal in the transverse Fourier coordinate.
            row=wave(p,h)@mu
            require(L*np.max(row)<=h/M*(1+1.e-12))
        v=wave(p,L//2)@mu.sum(axis=1)
        # The ratio to the row constant dominates a log.
        require(v*M>.14*log(L))
        print("L",L,"row bound %.6f"%(1/M),"variation %.6f"%v,
              "ratio/log(L) %.6f"%(v*M/log(L)))
    # Omitting the second orientation supports an arbitrary low mode:
    # put p=2pi/L and all the mass at tangential q=0. It obeys the
    # one-step bound alone but not the repeated dyadic shift bounds.
    L=4096
    p=2*pi/L
    require(wave(p,L//2)>3.9 and L*wave(p,1)<.01)
    # Better one-orientation example for the full repeated hypothesis:
    # random uniform q, p fixed at the first nonzero frequency.
    # Then every h has cost <= 4pi h/L, but variation at half-period is 4.
    for h in range(1,L+1):
        require(wave(p,h)<=2*pi*h/L*2)
    require(wave(p,L//2)>100*(4*pi/L)*log(L))

def pairs():
    # Under only three independent sign changes and a cyclic rotation,
    # a point with at least two nonzero entries has >=8 orbit points.
    # The three axes alone have an orbit of size six.
    for z in product(range(3),repeat=3):
        orbit=set()
        for s in product((-1,1),repeat=3):
            v=tuple(x*t for x,t in zip(z,s,strict=True))
            for i in range(3):
                orbit.add(v[i:]+v[:i])
        if z.count(0)<=1:
            require(len(orbit)>=8)
        if z.count(0)==2:
            require(len(orbit)==6 and z[0]*z[1]==0)
    # Conditional second moment in four real dimensions. Two independent
    # copies of a unit basis vector have expected squared inner product 1/4.
    # Allow the other signal only on the conditioning sigma-algebra.
    for k in range(1,8):
        p=[Q(t,sum([1,1,k,2])) for t in [1,1,k,2]]
        rho=sum(t*t for t in p)
        require(rho>=Q(1,4))
    # The test fails if the other signal can depend on both halves.
    # Uniform basis choice, second signal only when the basis vectors differ.
    require(Q(0)<Q(3,4)*Q(1,4))
    print("cyclic orbit counts and restriction on conditioning passed")

if __name__=='__main__':
    pairs()
    loads()
    scan()
    massive_free_field()
    print("PLANAR_CHECKS_OK")
