"""One-loop precision perturbations at real quantized background flux.
All compact paths and Hessians below are generated from scratch.
The full charged test uses a 4^4 torus; set OPENBLAS_NUM_THREADS=1.
"""
from itertools import product,permutations
from math import factorial,pi,cos
import numpy as np
from line_lab import star

rng=np.random.default_rng(174301)


def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def near(x,y,eps=1.e-10):
    e=np.max(abs(x-y))
    need(e<eps,e)
    return e


def lattice(L,f):
    sites=list(product(range(L),repeat=4))
    index={x:i for i,x in enumerate(sites)}
    z=np.ones(len(sites)*4,complex)
    d=np.zeros((len(z),len(sites)),complex)
    def step(x,v):
        mu=abs(v)-1
        y=list(x)
        y[mu]=(y[mu]+int(np.sign(v)))%L
        y=tuple(y)
        i=4*index[x if v>0 else y]+mu
        return y,i,z[i] if v>0 else z[i].conjugate()
    for e,x in enumerate(sites):
        if x[0]==L-1:
            z[4*e]=np.exp(-1j*f*L*x[1])
        z[4*e+1]=np.exp(1j*f*x[0])
        for v in range(1,5):
            y,i,t=step(x,v)
            d[i,e]-=1
            d[i,index[y]]+=t*t
    def ray(x,path):
        # (z,w) denotes z+w j. w is linear in an arbitrary left
        # tangent on positive links. Reversed links use conjugation.
        h=1
        J={}
        for v in path:
            x,i,t=step(x,v)
            if v<0:
                h*=t
            J[i]=J.get(i,0)+np.sign(v)*h*h
            if v>0:
                h*=t
        return h,{k:c*h.conjugate() for k,c in J.items()}
    return sites,index,step,ray,z,d


def product_jet(x,y):
    z,A=x
    u,B=y
    J={i:v*u.conjugate() for i,v in A.items()}
    for i,v in B.items():
        J[i]=J.get(i,0)+v*z
    return z*u,J


def rev(x):
    z,A=x
    return z.conjugate(),{i:-v for i,v in A.items()}


def addto(J,z,d):
    for k,v in d.items():
        J[k]=J.get(k,0)+v*z


def centered(L,f):
    sites,index,step,ray,z,d=lattice(L,f)
    out,ind,_,_,u,D=lattice(L//2,4*f)
    H=np.zeros((len(z),len(z)),complex)
    for x in sites:
        for a in range(1,5):
            for b in range(a+1,5):
                h=1
                items=[]
                y=x
                for v in (a,b,-a,-b):
                    y,i,t=step(y,v)
                    if v<0:
                        h*=t
                    items.append((i,np.sign(v)*h*h))
                    if v>0:
                        h*=t
                near(h,np.exp(1j*f) if (a,b)==(1,2) else 1.)
                for t,(i,A) in enumerate(items):
                    H[i,i]+=h.real
                    for j,B in items[:t]:
                        H[i,j]+=h*B*A.conjugate()
                        H[j,i]+=(h*B*A.conjugate()).conjugate()
    near(H@d,0.)
    rho=np.zeros(len(u))
    C=np.zeros((len(u),len(z)),complex)
    # The two independent order averages are multiplied as separate
    # quaternion jets. This retains the non-straight paths.
    connectors={}
    for x in out:
        a=tuple(2*t for t in x)
        for T in product((-1,0,1),repeat=4):
            moves=[v*(i+1) for i,v in enumerate(T) if v]
            b=tuple((k+r)%L for k,r in zip(a,T))
            m=0
            J={}
            for p in permutations(moves):
                U,F=ray(a,p)
                m+=U/factorial(len(moves))
                addto(J,1/factorial(len(moves)),F)
            connectors[a,T]=((m,J),b,2.**(-4-len(moves)))
    for x in out:
        a=tuple(2*t for t in x)
        for mu in range(4):
            j=ind[x]*4+mu
            y=step(step(a,mu+1)[0],mu+1)[0]
            M=0
            J={}
            for T in product((-1,0,1),repeat=4):
                A,b,p=connectors[a,T]
                B=connectors[y,T][0]
                W=ray(b,[mu+1,mu+1])
                U,F=product_jet(product_jet(A,W),rev(B))
                M+=p*U
                addto(J,p,F)
            rho[j]=abs(M)
            near(M/rho[j],u[j])
            for k,v in J.items():
                C[j,k]=v*u[j]/rho[j]
            target=(.5+.5*cos(2*f)*(.5+.5*cos(f/2)**2)
                    if mu<2 else .75+.25*cos(f/2)**2)
            near(rho[j],target)
    restriction=np.eye(len(sites))[[index[tuple(2*t for t in x)] for x in out]]
    near(C@d,D@restriction)
    # Incoming tree edge at every nonroot, chosen in a fixed order.
    fixed=[]
    for x in sites:
        for j,v in enumerate(x):
            if v%2:
                fixed.append(step(x,-1-j)[1])
                break
    keep=np.array(sorted(set(range(len(z)))-set(fixed)))
    return H[np.ix_(keep,keep)],C[:,keep],rho,D


def signlog(A):
    s,x=np.linalg.slogdet(A)
    need(abs(abs(s)-1)<1.e-6)
    return s.real,x.real


def full():
    L=4
    f=2*pi/L**2
    H,C,rho,d=centered(L,f)
    n,m=C.shape
    need((n,m)==(64,784))
    B=C*rho[:,None]**.5
    # Whitened terminal coordinates. P is a constrained Hessian,
    # X the output Hessian in those coordinates.
    def step(w):
        P=H+w*star(B)@B
        Y=np.linalg.solve(P,star(B))
        X=w*np.eye(n)-w**2*B@Y
        return P,X
    gamma=16.
    P,X=step(gamma)
    A=np.linalg.eigvalsh(P)
    W=np.linalg.eigvalsh(X)
    need(A[0]>0 and W[0]<0,A[0],W[0])
    near(X@(rho[:,None]**.5*d),0.)
    base=signlog(P)[1]-n*np.log(gamma)
    threshold=-1/W[0]
    trials=0
    bad=[]
    for z in (.05,.2,.5,.98,1.02,1.5,3.):
        a=threshold*z
        w=1/(1/gamma+a)
        Q,Y=step(w)
        J=np.eye(n)+a*X
        predicted=signlog(J)[1]
        actual=signlog(Q)[1]-n*np.log(w)-base
        near(predicted,actual,5.e-9)
        near(Y,np.linalg.solve(J,X),1.e-8)
        need(sum(np.linalg.eigvalsh(Q)<-1.e-8)==sum(1+a*W<0))
        bad.append(sum(np.linalg.eigvalsh(Q)<-1.e-8))
        # Omitting normalization breaks the ratio even at zero flux.
        need(abs(predicted-actual-n*np.log(w/gamma))>1.)
        trials+=1
    need(bad[0]==0 and bad[-1]>0,bad)
    print("4^4 one flux quantum, first pin eigenvalue",A[0],
          "extra variance threshold",threshold)
    print(trials,"determinant and inertia checks; negative multiplicities",bad)


def multilevel():
    # All determinant identities here use a real dimension convention
    # before the common 1/2. Include correlations and a null gauge.
    trials=0
    for depth in (1,2,3,6):
        for _ in range(10):
            d=5
            inv=np.diag([2.,1.3,3.,-.013,0.])
            K=[]
            N=np.zeros((d,d))
            T=inv
            T2=inv.copy()
            def block(Y,C,r):
                P=Y+star(C)@r@C
                return r-r@C@np.linalg.solve(P,star(C)@r),signlog(P)[1]-signlog(r)[1]
            delta=0.
            for j in range(depth):
                C=np.eye(d)+rng.normal(size=(d,d))*.1
                C[:,-1]=np.eye(d)[:,-1]
                A=rng.normal(size=(d,d))
                R=A.T@A+np.eye(d)
                t=rng.uniform(.03,2.)
                u,a=block(T,C,R)
                v,b=block(T2,C,R/(1+t))
                T,T2=u,v
                delta+=b-a
                N=C@N@C.T+np.linalg.inv(R)*t
            G=np.eye(d)+N@T
            near(delta,signlog(G)[1],2.e-9)
            near(T2,T@np.linalg.inv(G),5.e-9)
            # Add a gradient to the observation covariance factor.
            S=np.linalg.cholesky(N)
            S[-1]+=rng.normal(size=d)
            near(star(S)@T@S,star(np.linalg.cholesky(N))@T@np.linalg.cholesky(N))
            trials+=1
    print(trials,"multilevel histories, covariance gradients and determinant checks")


if __name__=="__main__":
    multilevel()
    full()
