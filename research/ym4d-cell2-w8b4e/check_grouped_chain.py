"""Short spatial chains and averaging before closing a periodic trace."""
from math import cos,sin,pi,sqrt,exp
from itertools import product
import numpy as np
from line_lab import su,star,norm,inner

rng=np.random.default_rng(803413)


def need(x,*msg):
    if not x:
        raise ArithmeticError(msg)


def near(x,y,t=1.e-11):
    need(np.linalg.norm(x-y)<t,np.linalg.norm(x-y))


def power(A,n):
    return np.linalg.matrix_power(A,n)


def chain_compression():
    # State = one neutral label and one cyclic gauge orbit. A marked
    # quaternion transforms by the diagonal subgroup at the common site.
    n=11
    w=np.arange(n)*(2*pi/n)
    R=np.diag([1.,-1.])
    x=np.tile(w,2)
    a=np.repeat([-1,1],n)
    G=np.broadcast_to(np.eye(2),(2*n,2,2))*np.exp(1j*x[:,None,None]*R)
    f=np.cos(x)*a
    A=np.exp((1+.5*np.outer(a,a))*np.cos(x[:,None]-x[None,:])+
             .7*np.outer(a,a))
    A/=np.max(np.linalg.eigvalsh(A))
    need(np.min(np.linalg.eigvalsh(A))>0)
    Q=su(np.array([.8,.1,-.35,.7]))
    W=G@Q@star(G)
    # Simultaneous gauge action on the increment is conjugation.
    D=.037*(W[:,None]-W[None,:])
    U=(np.eye(2)+D)/np.sqrt(1+np.sum(abs(D)**2,axis=(-2,-1))/2)[...,None,None]
    near(star(U),U.swapaxes(0,1))
    projs=[]
    for k in (0,1,2,4,n):
        P=sum(np.exp(1j*j*(x[:,None]-x[None,:])) for j in
              (range(-k,k+1) if k<n else range(n)))
        P*=(a[:,None]==a[None,:])/n
        near(P@P,P)
        projs.append(P.real)
    T=projs[0]@A
    L=14
    Z=np.trace(power(T,L))
    count=0
    for d in (1,2):
        for z in (1.,2j,3.+4j,-2.6):
            B=np.eye(2)+z*.5*(U-star(U))+z*z*(.5*(U+star(U))-np.eye(2))
            V=B if d==1 else np.einsum('ijkm,ijln->ijklmn',B,B).reshape(2*n,2*n,4,4)
            K=(V*A[...,None,None]).transpose(0,2,1,3).reshape(2*n*2**d,-1)
            for h in (2,4,7):
                traces=[]
                for P in projs:
                    C=np.kron(P,np.eye(2**d))
                    traces.append(np.trace(np.kron(power(T,L-h),np.eye(2**d))@
                                  power(C@K@C,h))/Z)
                # Only weights 2, -2 and 0 are added per copy; no factor h.
                near(traces[d+1],traces[-1])
                need(abs(traces[0]-traces[-1])>1.e-7)
                need(abs(traces[1]-traces[-1])>1.e-7)
                count+=1
    # Degenerate periods: replacing positive transfer by a matrix
    # whose kernel is entrywise positive is insufficient for the
    # basic PSD perturbation. Check projection without degree cut.
    need(abs(np.trace(power(A,L))/Z-1.)>.000001)
    print(count,"compressed marked traces and vacuum-only foils passed")


def polar(A):
    return A/np.sqrt(np.sum(abs(A)**2,axis=(-1,-2))/2)[...,None,None]


def random_near(shape,scale):
    u=rng.normal(size=tuple(shape)+(4,))*scale
    u[...,0]=1.
    return su(u)


def relative():
    # Two alternatives on a d-slab, reversal by adjoint + exchange.
    # The scalar transfer need not commute with either insertion.
    count=0
    for dim,L in product((2,3,7),(12,18,22,28)):
        X=rng.random((dim,dim))
        A=X@X.T
        A/=np.max(np.linalg.eigvalsh(A))
        Z=np.trace(power(A,L))
        U,V=[],[]
        for d in range(2):
            Y=random_near((dim,dim),.13)
            U.append(polar(Y+star(Y.swapaxes(0,1))))
        O,V=U
        mate=np.einsum("ijac,ijbd->ijabcd",O,V.conj()).reshape(dim,dim,4,4)
        K=(A[...,None,None]*mate).transpose(0,2,1,3).reshape(4*dim,-1)
        near(star(K),K)
        eig=np.linalg.eigvalsh(K)
        # Negative spectrum is allowed by the even test.
        q=np.eye(2).reshape(-1)/sqrt(2)
        J=np.kron(np.eye(dim),q[:,None])
        def dist(r):
            return 2-2*np.trace(power(A,L-r)@star(J)@power(K,r)@J).real/Z
        d1=dist(1)
        need(d1>0)
        for r in range(1,L,2):
            need(dist(r)<=2*r*d1+1.e-11)
        for r in range(2,L,2):
            need(dist(r)<=r*d1+1.e-11)
        count+=sum(eig<0)
    need(count>0)
    # A fixed relative phase on every positive step, with no reversal,
    # gives a quadratic rather than linear price in squared distance.
    need(1-cos(.4)>20*(40*(1-cos(.01))))
    print("signed real comparison powers,",count,"negative eigenvalues and drift foil")


def join():
    # For differing means the leading positional drift is a covariance
    # of the two fluctuations. Variables are deliberately correlated.
    trials=0
    for D in (2,4,8,16,100):
        for _ in range(100):
            x,y=su(rng.normal(size=(2,4)))
            s=10**rng.uniform(-4,-.8)
            g=random_near((D,),s)
            z=random_near((D,),s)
            a=x@g
            b=polar(g+z)@y
            aa,bb=a.mean(0),b.mean(0)
            c=(a@b).mean(0)
            err=(a-aa)@(b-bb)
            near(c-aa@bb,err.mean(0))
            if min(norm(aa),norm(bb),norm(c))>.5:
                bound=np.mean([norm(w)*norm(t) for w,t in zip(a-aa,b-bb)])
                need(norm(polar(c)-polar(aa)@polar(bb))<=8*bound+1.e-13)
                trials+=1
    # A polar step is not a homomorphism.
    a=su(np.array([[1.,1.,0.,0.],[1.,-1.,0.,0.]]))
    b=su(np.array([[1.,0.,1.,0.],[1.,0.,-1.,0.]]))
    need(norm(polar((a@b).mean(0))-polar(a.mean(0))@polar(b.mean(0)))>.7)
    # Same products in a different order can give the opposite error.
    need(norm(polar((a@b).mean(0))-polar((b@a).mean(0)))>1.3)
    print(trials,"paired-polar tests and a noncommuting foil")


if __name__=="__main__":
    chain_compression()
    relative()
    join()
