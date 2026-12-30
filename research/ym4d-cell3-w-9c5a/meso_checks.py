"""Gauge Ward identity, invisible constant mode, compression and variance tests."""
import numpy as np
from odd_checks import quat, mul, bracket, sh, axes, pairs
from scipy.linalg import solve, inv


def ad(u,x):
    x0 = np.zeros(x.shape[:-1]+(1,))
    return mul(mul(u,np.concatenate([x0,x],axis=-1)),u*[1,-1,-1,-1])[...,1:]


def wilson(U):
    s = 0.
    for i,j in pairs:
        a = mul(U[i],sh(U[j],i))
        b = mul(U[j],sh(U[i],j))
        s += .5*np.square(a-b).sum()
    return s


def ward():
    rng = np.random.default_rng(72581)
    n = 3
    a = rng.normal(size=(4,)+(n,)*4+(3,))
    U = quat(.18*a)
    z = rng.normal(size=a.shape)
    lam = rng.normal(size=a.shape[1:])
    b = np.broadcast_to(lam,z.shape)
    end = np.stack([ad(U[i],sh(lam,i)) for i in axes])
    vertical = b-end
    def H(x,y,t=2e-4):
        # D_x D_y S at a frozen y.
        v = 0.
        for p in [-1,1]:
            for q in [-1,1]:
                v += p*q*wilson(mul(quat(q*t*y),mul(quat(p*t*x),U)))
        return v/(4*t*t)
    def D(x,t=1e-5):
        return (wilson(mul(quat(t*x),U))-wilson(mul(quat(-t*x),U)))/(2*t)
    assert abs(D(vertical))<2e-6
    a1,a2 = H(z,vertical),H(vertical,z)
    d1,d2 = D(bracket(z,end)),D(bracket(z,b))
    print("two Ward orders",a1,d1,a2,d2)
    assert abs(a1-d1)<1e-4 and abs(a2-d2)<1e-4
    assert abs(a1-d2)>1.
    # Use a real cosine wave and the matching periodic potential.
    x = np.indices((n,)*4)[1]
    c = np.array([.1,.3,.7])
    f = np.cos(2*np.pi*x/n)
    v = np.zeros_like(z)
    v[1] = f[...,None]*c
    g = np.real(np.exp(2j*np.pi*x/n)/(1-np.exp(2j*np.pi/n)))[...,None]*c
    end = np.stack([ad(U[i],sh(g,i)) for i in axes])
    e = v-g+end
    assert np.max(abs(g-sh(g,1)-v[1]))<1e-14
    assert abs(H(v,v)-H(e,e)-D(bracket(e,end)))<1e-4
    print("displacement, transverse residual, bracket",H(v,v),H(e,e),D(bracket(e,end)))


def frequency():
    rng = np.random.default_rng(52810)
    for m in [1,3,15,121]:
        n = 2*m+1
        modes = np.arange(-m,m+1)
        q = (2*np.arange(n)+1)*np.pi/n
        F = np.exp(1j*np.outer(q,modes))
        weights = F.sum(axis=1).conj()/n
        coeff = rng.normal(size=n)
        assert abs(weights@(F@coeff)-coeff.sum())<2e-11
        assert max(abs(weights))<=1+1e-12 and min(abs(1-np.exp(1j*q)))>1/n
        # Positive type and nonnegative, range 2m+1. Invisible
        # at every sample above, equals one at the missing constant mode.
        fake = ((1+np.cos(n*q))/2)
        assert max(abs(fake))<1.e-12
        print("band, interpolation weight norm, missed value without range bound",
              m,np.sum(abs(weights)),1-float(abs(weights@fake)))


def patch_test():
    rng = np.random.default_rng(2603)
    # Gaussian residual variables have a banded positive precision H.
    n = 180
    A = np.diag(3+.1*rng.normal(size=n))+np.diag(-np.ones(n-1),1)
    H = A.T@A
    F = rng.normal(size=(n,4))
    F[:80] = 0
    F[100:] = 0
    M = 1+F.T@F
    J = F.T@A
    def schur(G,B,C):
        return G-B@solve(C,B.T,assume_a="pos")
    S0 = schur(M,J,H)
    # Adding any free-link lift to the prescribed terminal tangent.
    L = rng.normal(size=(n,4))
    M1 = M+J@L+L.T@J.T+L.T@H@L
    assert np.linalg.norm(S0-schur(M1,J+L.T@H,H))<1e-10
    assert np.linalg.norm(M1-M)>10
    inv0 = inv(H)
    errors = []
    for k in [2,4,8,12]:
        s = slice(90-k,90+k+1)
        errors.append(abs(inv0[90,90]-inv(H[s,s])[k,k]))
    assert errors[-1]<1e-10 and all(b<a for a,b in zip(errors,errors[1:]))
    print("compressed inverse errors",errors)
    # Product of conditioned local laws has zero conditional correlation.
    # A common unfixed binary boundary mean can nevertheless couple them.
    rates = [inv(H[:k,:k])[0,-1] for k in (2,6,12)]
    assert rates[0]>1e-3 and rates[-1]<1e-5
    print("boundary response sizes",rates)


if __name__=="__main__":
    ward()
    frequency()
    patch_test()
