"""Critical two-dimensional subdivision, in the adjoint variation variables.

Normalized quaternion conventions. Deterministic periodic checks of the
derivative, the leading curvature term, and its cancellation. No Monte Carlo.
"""
from math import pi
import numpy as np

rng=np.random.default_rng(804433)


def need(ok,*msg):
    if not ok:
        raise ArithmeticError(msg)


def near(a,b,atol=3.e-10):
    need(np.allclose(a,b,atol=atol,rtol=1.e-10),np.max(abs(a-b)))


def conj(x):
    return x*np.array((1.,-1.,-1.,-1.))


def mul(x,y):
    a,b=x[...,:1],x[...,1:]
    c,d=y[...,:1],y[...,1:]
    return np.concatenate((a*c-(b*d).sum(axis=-1,keepdims=True),
                           a*d+c*b+np.cross(b,d)),axis=-1)


def unit(q):
    return q/np.linalg.norm(q,axis=-1,keepdims=True)


def im(q):
    return q[...,1:]


def pure(a):
    return np.concatenate((np.zeros_like(a[...,:1]),a),axis=-1)


def rot(q,a):
    xyz=q[...,1:]
    t=2*np.cross(xyz,a)
    return a+q[...,:1]*t+np.cross(xyz,t)


def move(a,x):
    return np.roll(a,(-x[0],-x[1]),axis=(0,1))


def unitvec(i):
    return (1-i,i)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def minus(x):
    return (-x[0],-x[1])


def pieces(U,i,s):
    # parallel paths of length two with an optional sided detour
    steps=[(i,1),(i,1)]
    if s:
        steps=[(1-i,s)]+steps+[(1-i,-s)]
    P=np.array([1.,0,0,0])
    off=(0,0)
    marks=[]
    for k,sgn in steps:
        d=unitvec(k)
        if sgn>0:
            marks.append((k,off,sgn,P))
            P=mul(P,move(U[:,:,k],off)[::2,::2])
            off=add(off,d)
        else:
            off=add(off,minus(d))
            P=mul(P,conj(move(U[:,:,k],off)[::2,::2]))
            marks.append((k,off,sgn,P))
    return P,marks


def ac(U,u=None):
    # Output V, corrected pullback J* and unperturbed transported pullback T*.
    n=len(U)
    j=np.zeros(U.shape[:-1]+(3,))
    t=j.copy()
    a=np.empty((n//2,n//2,2,4))
    def put(g,k,off,v):
        # Add the values at the coarse sites shifted by off.
        x=(np.arange(0,n,2)+off[0])%n
        y=(np.arange(0,n,2)+off[1])%n
        g[x[:,None],y[None,:],k]+=v
    for i in range(2):
        P={s:pieces(U,i,s) for s in (0,1,-1)}
        W={0:.5,1:.25,-1:.25}
        q=sum(W[s]*P[s][0] for s in P)
        rho=np.linalg.norm(q,axis=-1,keepdims=True)
        v=a[:,:,i]=q/rho
        if u is None:
            continue
        b=u[:,:,i]
        for s,(Q,terms) in P.items():
            # adjoint of a -> Im(a Q bar(v))/rho
            coeff=im(mul(pure(b),mul(v,conj(Q))))/rho
            for k,off,sign,G in terms:
                put(j,k,off,W[s]*sign*rot(conj(G),coeff))
                if k==i:
                    put(t,k,off,W[s]*sign*rot(conj(G),b))
        # -h(start)+Ad_v h(end), retaining only the longitudinal
        # parts with the reference straight transport for T.
        for off,c,h in [((0,0),-b,-b),
                        (add(unitvec(i),unitvec(i)),rot(conj(v),b),
                         rot(conj(P[0][0]),b))]:
            for k in range(2):
                prev=add(off,minus(unitvec(k)))
                edge=move(U[:,:,k],prev)[::2,::2]
                put(j,k,off,.25*c)
                put(j,k,prev,-.25*rot(edge,c))
                if k==i:
                    put(t,k,off,.25*h)
                    put(t,k,prev,-.25*rot(edge,h))
    return a,j,t


def plaquettes(U):
    a=mul(U[:,:,0],move(U[:,:,1],(1,0)))
    b=mul(U[:,:,1],move(U[:,:,0],(0,1)))
    return mul(a,conj(b))


def phi(U,u):
    return np.sum(u[:,:,0]*np.cross(im(plaquettes(U)),u[:,:,1]))


def n2(a):
    return np.sum(a*a)


def energy(U,u):
    return n2(u)+4./3*phi(U,u)


def gradients(U,u):
    return sum(n2(u-rot(U[:,:,k,None,:],move(u,unitvec(k)))) for k in range(2))


def gauge(U,g):
    return np.stack([mul(mul(g,U[:,:,k]),conj(move(g,unitvec(k)))) for k in range(2)],axis=2)


def logs(U,V):
    return im(mul(U,conj(V)))


def finite():
    for n in (6,10,14):
        for eps in (0.,.001,.03,.12):
            U=pure(rng.normal(size=(n,n,2,3))*eps)
            U[...,0]=1
            U=unit(U)
            u=rng.normal(size=(n//2,n//2,2,3))
            V,j,t=ac(U,u)
            g=unit(rng.normal(size=(n,n,4)))
            v=rot(g[::2,::2,None],u)
            Z,h,k=ac(gauge(U,g),v)
            near(Z,gauge(V,g[::2,::2]))
            near(rot(g[:,:,None],j),h)
            near(rot(g[:,:,None],t),k)
            near(energy(U,j),energy(gauge(U,g),h))
            need(n2(t)<=n2(u)+1.e-11)
            if not eps:
                near(j,t)
                near(n2(u)-n2(t),gradients(V,u)/8)
            X=rng.normal(size=j.shape)
            ds=1.e-6
            K=pure(ds*X)
            K[...,0]=1
            D=(logs(ac(mul(unit(K),U))[0],V)-
               logs(ac(mul(conj(unit(K)),U))[0],V))/(2*ds)
            G=np.zeros((n,n,3))
            for k in range(2):
                i=minus(unitvec(k))
                G+=(X[:,:,k]-rot(conj(move(U[:,:,k],i)),move(X[:,:,k],i)))/4
            G=G[::2,::2]
            for k in range(2):
                D[:,:,k]+=-G+rot(V[:,:,k],move(G,unitvec(k)))
            near(np.sum(D*u),np.sum(X*j),3.e-8)
    print("12 differential, flat dissipation, gauge and energy tests")


def magnetic(n,sgn=1):
    # Z-axis phase, U(1) charge two for imaginary X+iY.
    x,y=np.indices((n,n))
    B=2*pi*sgn/n**2
    angles=np.stack((-B*y,B*n*x*(y==n-1)),axis=-1)
    U=np.stack((np.cos(angles),0*angles,0*angles,np.sin(angles)),axis=-1)
    near(plaquettes(U),np.array([np.cos(B),0,0,np.sin(B)]))
    return U,B


def landau(n,sgn=1,pol=1):
    U,B=magnetic(n,sgn)
    x,y=np.indices((n//2,n//2))*2
    # For the convention D_x=d_x-2i B y the torus transition is
    # f(x,y+n)=exp(2iBnx) f(x,y).
    a=sum(np.exp(2j*B*n*m*x-abs(B)*(y-n*m)**2)
          for m in range(-4,6))
    b=np.stack((a.real,a.imag,0*x),axis=-1)
    c=sgn*pol*np.stack((a.imag,-a.real,0*x),axis=-1)
    u=np.stack((b,c),axis=2)
    u/=np.linalg.norm(u)
    return U,B,u


def bending():
    for pol in (1,-1):
        prev=1.
        for n in (16,32,64,128,256):
            U,B,u=landau(n,1,pol)
            V,j,t=ac(U,u)
            raw=(n2(j)-n2(u))/B
            corr=(energy(U,j)-energy(V,u))/B
            diss=(n2(u)-n2(t))/B
            alpha=(n2(j)-n2(t))/(phi(V,u)-phi(U,j))
            print(n,pol,"raw, corrected, dissipation, coefficient",
                  *(round(float(x),8) for x in (raw,corr,diss,alpha)))
            if n>=64:
                need(abs(alpha-4/3)<prev)
                prev=abs(alpha-4/3)
            if n==256:
                need(abs(alpha-4/3)<.002)
                need(corr<-.85 and abs(corr+diss)<.005)
                if pol==1:
                    need(raw>.8)
                    need((n2(j)-n2(u))/(B*B)>1000)
                    need(energy(U,j)<energy(V,u))
    print("magnetic growth without the curvature correction and both polarizations")


if __name__=="__main__":
    finite()
    bending()
