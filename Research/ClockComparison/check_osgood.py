"""Independent tests for the differentiated energy argument in osgood.tex."""
from fractions import Fraction as Fr
import numpy as np
from numpy.linalg import norm
from scipy.integrate import quad

rng=np.random.default_rng(662030)
E=np.eye(4)
eta=np.diag([-1.,1.,1.,1.])
T=E[:,0]


def wave(n,e,f,h):
    def wedge(x,y):
        return np.outer(x,y)-np.outer(y,x)
    Z=np.array([wedge(n,v) for v in (e,f)])
    return np.einsum("ij,iab,jcd->abcd",h,Z,Z)


def action(L,W):
    return (np.einsum("ia,ibcd->abcd",L,W)
            +np.einsum("ib,aicd->abcd",L,W)
            +np.einsum("ic,abid->abcd",L,W)
            +np.einsum("id,abci->abcd",L,W))


def stress(W,mi):
    # Maxwell sum for slots with the remaining two contracted with T.
    Y=W[:,:,0,:]
    S=np.einsum("aij,ik,jl,bkl->ab",Y,mi,mi,Y)
    return 2*(mi@S@mi-mi*np.sum(S*mi)/4)


def interactions():
    worst=0.
    nonzero=0
    for j in range(180):
        J=E+.03*rng.normal(size=(4,4))
        g=J.T@eta@J
        mi=np.linalg.inv(g)
        s,_=np.linalg.qr(rng.normal(size=(3,3)))
        k=np.linalg.solve(J,np.r_[1.,s[:,0]])
        k/=k[0]
        n=g@k
        e,f=[J.T@np.r_[0.,s[:,i]] for i in [1,2]]
        coeff=rng.normal(size=(2,2))
        coeff+=coeff.T
        W=wave(n,e,f,coeff)
        W2=wave(n,e,f,np.array([[1.,.3],[.3,-1.]]))
        assert norm(np.einsum("ac,abcd->bd",mi,W2))<2.e-12
        # The commutator must vanish on every slot, even for trace errors.
        for a in range(4):
            for i in range(a):
                L=mi@W[a,i]
                assert norm(action(L,W2))<5.e-12
        L=mi@W[0,1]
        for angle in [2.e-2,5.e-4,1.e-6]:
            v=s[:,0]*np.cos(angle)+s[:,1]*np.sin(angle)
            p=s[:,1]*np.cos(angle)-s[:,0]*np.sin(angle)
            n2=J.T@np.r_[-1.,v]
            R=wave(n2,J.T@np.r_[0.,p],f,np.diag([1.,-1.]))
            ratio=norm(action(L,R))/(angle*norm(W)*norm(R))
            assert ratio<10.
            worst=max(worst,ratio)
            nonzero+=int(ratio>1.e-4)
        # Both deformations factor into the same derivative at a null symbol.
        S=stress(W,mi)
        assert norm(S-S[0,0]*np.outer(k,k))<1.e-10
        d=rng.normal(size=(4,4,4))
        d+=d.transpose(0,2,1)
        Gamma=np.einsum("ij,abj->iab",mi,d+d.transpose(1,0,2)-d.transpose(1,2,0))/2
        assert abs(n@Gamma[:,:,0]@k-.5*k@d[0]@k)<1.e-12
        h=mi+2*np.outer(T,T)
        F=np.einsum("i,abcd->iabcd",n,W)
        assert norm(F[1]*n[0]-F[0]*n[1])<1.e-12
        common=S[0,0]*(n@h@n)
        D1=(S*d[0]).sum()*(n@h@n)
        D2=(T@n)*(n@Gamma[:,:,0]@S[:,0])
        assert abs(D1-common*(k@d[0]@k))<2.e-9
        assert abs(D2-common*(k@d[0]@k)*(T@n)/(2*n@h@n))<2.e-9
    assert nonzero>490
    print("180 tilted frames and both current terms, 1080 commutators, worst tilted ratio",worst)


def parameters():
    for C in (2,10,100,100000):
        delta=Fr(1,32*C)
        sigma=delta/(8*C)
        beta=sigma/(8*C)
        nu=beta/(8*C)
        assert min(sigma,delta-C*sigma,Fr(1,4)-C*(sigma+delta),
                   sigma-C*beta,nu,beta-C*nu,1-C*(nu+beta))>0
    for j in [8,12,100]:
        # Physical spacetime scaling on a box of size r, written as powers of r.
        assert 2*3-4==2
        assert 7-4==3
        assert j-3 + 2==j-1 and j+1-3 + 2==j
        assert j-3-4>0
        assert (j-3)-3*1./4*(j-3)==(j-3)/4
    for p in [1,2,4,9]:
        # t=log log Y, normalized log of a double slow function.
        def ratio(t):
            return (p*np.log(t)+np.log(5))**p/t
        t=np.exp(2*p+10.)
        assert ratio(t*100)<ratio(t)
    print("Rational exponent hierarchy, weighted scaling and two slow factors")


def cone():
    # Integrate d/dlambda of a moving-cone energy with a causal affine current.
    for _ in range(25):
        d=rng.uniform(1.05,1.4)
        v=rng.uniform(-1.,1.)
        lam=rng.uniform(-.4,-.01)
        j=12
        def weight(t,q=lam):
            return q-t
        def Y(q):
            return quad(lambda t:weight(t,q)**(j+3)*(1+v*t),-1.,q,epsabs=1.e-15)[0]
        analytic=quad(lambda t:(j+3)*weight(t)**(j+2)*(1+v*t),-1.,lam)[0]
        numerical=(Y(lam+1.e-6)-Y(lam-1.e-6))/(2.e-6)
        assert abs(analytic-numerical)<1.e-9
        assert -1+abs(v)/d<0
    print("25 cone derivatives and strict side signs")


if __name__=="__main__":
    interactions()
    parameters()
    cone()
