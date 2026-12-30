"""Weighted gauge, null sign and exact Bianchi checks for puncture.tex."""
import numpy as np
from numpy.linalg import norm
import sympy as sp
from itertools import combinations_with_replacement

eta = np.diag([-1.,1.,1.,1.])
rng = np.random.default_rng(8791131)
vs = rng.uniform(-.068,.068,(311,3))
v = np.column_stack((np.ones(len(vs)),vs))
m = np.linalg.solve(v.T@v,v.T)
dt = np.eye(4)[0]
pairs = list(combinations_with_replacement(range(4),2))
basis = []
for i,j in pairs:
    H = np.zeros((4,4))
    H[i,j] = H[j,i] = 1
    basis.append(H/norm(H))


def gauge(z, a):
    return np.outer(z,a)+np.outer(a,z)


def M(u,k,H):
    return -.5*(m@(np.einsum("ia,ab,ib->i",v,H,v)/(u-1j*(v@k))))


def connection(Y):
    return np.einsum("ae,ebc->abc",eta,
        (Y.transpose(1,0,2)+Y.transpose(1,2,0)-Y)/2)


def ric(z,H):
    C = connection(np.einsum("a,bc->abc",z,H))
    return np.einsum("a,adb->bd",z,C)-np.einsum("d,aab->bd",z,C)


def stress(X):
    C = connection(X)
    B = np.einsum("aae,edb->bd",C,C)-np.einsum("ade,eab->bd",C,C)
    return B-.5*eta*np.sum(B*eta)


def weighted_symbols():
    smallest = 1.
    for j in range(140):
        u = rng.uniform(.007,.995)
        k = rng.normal(size=4)
        k *= np.sqrt(1-u*u)/norm(k)
        z = 1j*k-u*dt
        a = rng.normal(size=4)+1j*rng.normal(size=4)
        assert norm(M(u,k,gauge(z,a))-a) < 2.e-12
        assert norm(ric(z,gauge(z,a))) < 4.e-14
        s = np.stack([np.r_[ric(z,H).ravel(),M(u,k,H)] for H in basis],axis=1)
        smallest = min(smallest,np.linalg.svd(s,compute_uv=False)[-1])
        assert abs(z@eta@z)**2 >= u**4-1.e-14
    print("140 damped symbols, minimum sampled singular value",smallest)
    assert smallest > 1.e-6
    worst = 0.
    for _ in range(240):
        Q,_ = np.linalg.qr(rng.normal(size=(3,3)))
        k = np.r_[rng.choice([-1,1]),Q[:,0]]/np.sqrt(2)
        z = 1j*k
        a,b = rng.normal(size=2)+1j*rng.normal(size=2)
        H0 = np.zeros((4,4),complex)
        H0[1:,1:] = Q[:,1:]@np.array([[a,b],[b,-a]])@Q[:,1:].T
        H = H0-gauge(z,M(0.,k,H0))
        assert norm(ric(z,H))+norm(M(0.,k,H)) < 1.e-12
        X = np.einsum("a,bc->abc",z,H)
        B = stress(X.real)+stress(X.imag)
        err = norm(B+.25*norm(H0)**2*np.outer(k,k))
        worst = max(err,worst)
        assert err < 1.e-12
        assert -B[0,0] > .08*norm(H)**2
    print("240 gauge-fixed complex null polarizations, worst tensor error",worst)


def divergence():
    # Flat metric in nonconstant coordinates -dt^2 + t^2 dx^2 + dy^2 + dz^2.
    # Use the exact diagonal Bianchi I formula for G with a homogeneous
    # diagonal perturbation. Check divergence of its linear coefficient
    # in h, and that the quadratic identity requires the varied divergence.
    t,s = sp.symbols("t s",positive=True)
    n = 1+s*t
    a = [t+s*t**2,1+s*t**3,1+s*t**4]
    H = [sp.diff(y,t)/(n*y) for y in a]
    G00 = n**2*sum(H[i]*H[j] for i,j in [(0,1),(0,2),(1,2)])
    Gii = []
    for i in range(3):
        x,y = [H[j] for j in range(3) if i!=j]
        Gii.append(-a[i]**2*((x+y).diff(t)/n+x*x+y*y+x*y))
    def div(N,A,gtt,gii):
        return sp.factor(-gtt.diff(t)/N**2+2*N.diff(t)*gtt/N**3
            -sum(a0.diff(t)/a0*(gtt/N**2+g0/a0**2) for a0,g0 in zip(A,gii)))
    assert div(n,a,G00,Gii) == 0
    fixed = div(sp.S.One,[t,sp.S.One,sp.S.One],G00,Gii)
    assert fixed.diff(s).subs(s,0) == 0
    assert sp.factor(fixed.diff(s,2).subs(s,0)) != 0
    print("contracted Bianchi, varying vacuum reference and linear coefficient")


def localization():
    for r in [0.01,0.005,0.0001]:
        a = r/16
        for _ in range(300):
            x = rng.normal(size=3)
            V = vs[rng.integers(0,len(vs))]
            t = -r*min(x@x,36.)+rng.random()/5
            step = rng.random()
            y = x+step*V
            assert t+step > -r*min(y@y,36.)
            assert 2*a/r+(2*a)**2 < 1.
    print("preservation of the agreement graph, support of the cutoff")


if __name__ == "__main__":
    weighted_symbols()
    localization()
    divergence()
