"""Analytic sign selectors, covariance kernels and contour tests for Wilson tori."""
from itertools import combinations,product
from math import pi
import cmath
import numpy as np
from scipy.integrate import quad
from scipy.special import erf
from stencil import E, adj, expq, fresh, gauge, qmul, check, move
from torus_chart_checks import shifts, scalar


def pauli(u):
    w,x,y,z=np.moveaxis(u,-1,0)
    return np.stack([w+1j*x,y+1j*z,-y+1j*z,w-1j*x],axis=-1).reshape(u.shape[:-1]+(2,2))


def green(u,flip=None):
    # Exact analytic SU(2) continuation, using transported inverses, not
    # Hermitian adjoints of a complex continuation.
    n=u.shape[0]
    M=(1+8*n*n)*np.eye(2*n**4,dtype=complex)
    for x in np.ndindex((n,)*4):
        i=2*np.ravel_multi_index(x,(n,)*4)
        for k in range(4):
            j=2*np.ravel_multi_index(tuple((x+E[k])%n),(n,)*4)
            v=u[x+(k,)]
            fac= -n*n*(-1 if flip==k and x[k]==n-1 else 1)
            M[i:i+2,j:j+2]+=fac*pauli(v)
            M[j:j+2,i:i+2]+=fac*pauli(adj(v))
    G=np.linalg.inv(M)
    return np.trace(G@G@G)


def angles(n,q,p=3):
    _,x=shifts(n)
    return float(2*np.sum((1+n*n*scalar(x+q/n))**(-p)))


def h(z,m):
    return .5*(1+erf(m**.5*z))


def selectors():
    rng=np.random.default_rng(596)
    n=3
    q=np.array([.45,.12,-.27,.21])*pi
    u=qmul(fresh(n),expq(q[:,None]*np.array([1.,0.,0.])/n))
    A=gauge(u,expq(rng.normal(size=(n,)*4+(3,))))
    G=green(A)
    check(abs(G-angles(n,q))<1.e-11,'fundamental trace at flat data')
    for j in range(4):
        w=green(A,j)
        check(abs(w-angles(n,q+pi*E[j]))<1.e-11,'flipped fundamental trace')
        check((G-w).real>0.,'selector sign')
    # Continue z in complex directions. Sinc here is analytic without any
    # use of complex norms along the path.
    z=rng.normal(size=(n,)*4+(4,3))
    z-=z.mean(axis=(0,1,2,3))
    r=np.linalg.norm(z,axis=-1,keepdims=True)
    def F(t):
        v=np.concatenate([np.cos(t*r),np.sin(t*r)*z/r],axis=-1)
        return green(qmul(v,u))
    f=F(0)
    t=.0002*(1+1j)
    q1=(F(t)-f)/t**2
    q2=(F(t/2)-f)/(t/2)**2
    print('complex selector after subtracting its constant, divided by t^2',q1,q2)
    check(abs(q1-q2)<.02,'zero linear term on mean-free slice')
    for n in [4,6,9,16]:
        q=np.array([.49,-.31,.25,.17])*pi
        data=[]
        for d in [-.15,-.03,.0,.03,.15]:
            q[0]=pi/2+d
            w=angles(n,q)-angles(n,q+pi*E[0])
            data.append(round(w,8))
            check(w*d<0 if d else abs(w)<1.e-12,'selector through angular cut')
            if d:
                check(abs(w/d)>.0001,'sign comparison away from zero')
        # Adjoint substitution cannot detect a central sign.
        check(abs(angles(n,2*q)-angles(n,2*q+2*pi*E[0]))<1.e-11,'adjoint blindness')
        print('side, signed resolvent contrasts',n,data)
    for _ in range(150):
        z=rng.normal(size=4)+1j*rng.normal(size=4)/100
        m=64.
        test=sum(np.prod(h(z*np.asarray(s),m)) for s in product([1,-1],repeat=4))
        check(abs(test-1)<1.e-12,'partition on complex data')
        growth=np.sqrt(m)*abs(z.imag)*np.exp(m*z.imag**2)
        check(np.all(abs(h(z,m)-h(z.real,m))<=growth+1.e-13),'selector growth')
    # A straight loop grows at arbitrarily small hard energy norm in the
    # complex tube: a constant imaginary log along a line, subtract its mean.
    for n in [10**4,10**8,10**12]:
        eta=.1*n**(-.125)
        logmean=eta*np.sqrt(n)*(1.-1/n**3)-3*np.log(n)-np.log(2.)
        print('straight-loop foil, hard norm and log averaged growth',
              np.sqrt(6.)*eta,logmean)
    check(logmean>40 and eta<.01,'exceptional line defeats a straight holomorphic selector')


def covariance():
    for d in [3,4]:
        rows=[]
        for n in ([8,16,32,64,96] if d==3 else [4,8,12,16,24,32]):
            x=4*np.sin(pi*np.arange(n)/n)**2
            w=sum(x.reshape(tuple(n if j==k else 1 for j in range(d))) for k in range(d))
            w[(0,)*d]=np.inf
            G=np.fft.ifftn(1/w).real
            rows.append([np.sum(abs(G)**3),np.sum(G**2),np.mean((1/w)**1.5)**2])
            check(rows[-1][0]<=rows[-1][2]+1.e-10,'Hausdorff-Young')
            print('dimension, side, Green cube and square sums, cube bound',d,n,
                  np.asarray(rows[-1]).round(7))
        check(rows[-1][1]>rows[0][1]*1.4,'square sum foil')
        if d==4:
            check(rows[-1][0]<.01,'integrable three-covariance test')
        else:
            check(rows[-1][0]>rows[0][0]*1.6,'three-dimensional borderline')


def cubic():
    # Fourier sample the actual ordinary four-dimensional hard component at a=0.
    rng=np.random.default_rng(3060)
    ax=tuple(range(4))
    for n,count in [(3,320),(5,260),(7,108)]:
        h=(np.exp(2j*pi*np.indices((n,)*4)/n)-1).transpose(1,2,3,4,0)[...,None]
        s=(abs(h)**2).sum(axis=-2,keepdims=True)
        s[(0,)*4]=np.inf
        out=[]
        for _ in range(count):
            X=np.fft.fftn(rng.normal(size=(n,)*4+(4,3)),axes=ax)
            z=np.fft.ifftn((X-h*(h.conj()*X).sum(axis=-2,keepdims=True)/s)/np.sqrt(s),axes=ax).real
            val=0.
            for i,j in combinations(range(4),2):
                line=[z[...,i,:],move(z[...,j,:],i),-move(z[...,i,:],j),-z[...,j,:]]
                quadratic=sum(np.cross(a,b) for a,b in combinations(line,2))
                val+=(sum(line)*quadratic).sum()
            out.append(val/n**2)
        print('real hard cubic, n, normalized mean and variance',n,np.mean(out),np.var(out))
        check(abs(np.mean(out))<.3 and .08<np.var(out)<5,'hard cubic variance scaling')


def contour():
    # Check radial rotation with the outer arc for an asymmetric stable
    # model and the necessity of keeping the analytic Jacobian on the new ray.
    def integ(f,a,b):
        return quad(f,a,b,complex_func=True,epsabs=2.e-13)[0]
    for phase in [.3,.95,1.27]:
        B=18*cmath.exp(1j*phase)
        f=lambda z:(1+.4*z*z)*cmath.exp(-B*(z*z/2+.3*z**3+.25*z**4))
        r=.49
        ori=integ(f,-r,r)
        w=cmath.exp(-.5j*phase)
        rot=integ(lambda x:f(w*x)*w,-r,r)
        arc=integ(lambda t:1j*r*cmath.exp(1j*t)*(f(r*cmath.exp(1j*t))+
                        f(-r*cmath.exp(1j*t))),-.5*phase,0.)
        check(abs(ori-rot-arc)<1.e-12,'complex contour equality')
        check(abs(ori-rot/w-arc)>.04,'missing Jacobian phase')
        print('phase, radial rotation error, arc',phase,abs(ori-rot-arc),abs(arc))


if __name__=='__main__':
    selectors()
    covariance()
    cubic()
    contour()
