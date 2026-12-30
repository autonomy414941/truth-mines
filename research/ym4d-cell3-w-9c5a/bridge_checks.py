"""Tests for the lift, truncated conditional score, HS gain and exponents."""
from fractions import Fraction as Q
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix, hstack, diags
from stencil import expq
from spatial_checks import center, square


def interpolate(w):
    # Componentwise flat interpolation. Both halves have the same value.
    d = w.shape[-2]
    A = []
    for mu in range(d):
        a = w[...,mu,:]/2
        for nu in range(d):
            b = a if nu==mu else .5*(a+np.roll(a,-1,axis=nu))
            a = np.stack([a,b],axis=nu+1)
            a = a.reshape(a.shape[:nu]+(a.shape[nu]*2,)+a.shape[nu+2:])
        A.append(a)
    return np.stack(A,axis=-2)


def lift():
    rng = np.random.default_rng(538)
    w = np.zeros((8,8,8,3,3))
    w[...,1,2] = (np.arange(8)-4)[:,None,None]/4
    z = interpolate(w)
    assert np.max(abs(z[:-1,...,1,2]-(np.arange(15)-8)[:,None,None]/16))==0
    # If the cone is one site short the very last average wraps around.
    bad = square(center(center(expq(1.e-5*z))))[2,2,2,3]/1.e-5
    assert abs(bad-7/8)<1.e-8
    w = np.zeros((12,12,12,3,3))
    w[...,1,2] = (np.arange(12)-6)[:,None,None]/4
    z = interpolate(w)
    # Perturb the logarithms before the two spatial steps, as in a fixed
    # residual-coordinate variation. The center at (12,12,12) is retained.
    A = rng.normal(size=z.shape)
    out = []
    for a in [.01,.001,.0001,0.]:
        def read(t):
            q = expq(a*A+t*z)
            return square(center(center(q)))[3,3,3,1:]
        eps = 1.e-5
        y = (read(eps)-read(-eps))/(2*eps)
        out.append(np.linalg.norm(y-[0,0,1]))
    assert out[-1]<1.e-8 and out[2]<out[0]/40
    print("errors of lifted spatial response",out)


def score():
    n = 256
    x = 2*np.pi*np.arange(n)[:,None]/n
    y = x.T
    a,b,k = 1.7,4.1,.3
    p = np.exp(a*np.cos(x)+b*np.cos(y-x))
    p /= p.sum()
    # X=d_y, Y=k*d_x acting on the conditional variable x.
    Z = k*a*np.sin(x)+(1-k)*b*np.sin(y-x)
    S = b*np.sin(y-x)
    def cond(f):
        return (p*f).sum(axis=0)/p.sum(axis=0)
    B = cond(S)
    assert np.max(abs(B-cond(Z)))<1.e-13
    f = np.sin(x)
    derivative = np.sum(p*k*np.cos(x))
    marginal = np.sum(p*f*B)
    result = np.sum(p*f*(B+Z-cond(Z)))
    assert abs(result-derivative)<1.e-13 and abs(marginal-derivative)>.1
    print("lifted derivative, marginal alone, with conditional residual",
          derivative,marginal,result)


def shape(n,m):
    # Interpolation in four dimensions for direction zero from side m to n.
    s = n//m
    z = np.indices((n,)*4).reshape(4,-1)
    sh = z//s
    theta = z/s-sh
    J = np.arange(n**4)
    I,T = [],[]
    for k in product([0,1],repeat=3):
        off = np.array([0,*k])[:,None]
        t = np.where(off,theta,1-theta)[1:].prod(axis=0)/s
        I.append(np.ravel_multi_index(tuple((sh+off)%m),(m,)*4))
        T.append(t)
    return csr_matrix((np.concatenate(T),(np.tile(J,8),np.concatenate(I))),
                      shape=(n**4,m**4))


def fourth():
    rng = np.random.default_rng(2121)
    for h in [2,4,8]:
        U = [shape(h,2**k) for k in range(h.bit_length())]
        A = hstack(U,format="csr")
        # Worst aligned signs, all generations retained. Dropping tree
        # variables passes to a compression and can only improve the bound.
        G = (A.T@A).tocsr()
        q = np.linalg.norm(G.data)/h
        assert q<=h*(1+np.log2(h))**2+1.e-8
        for s in [-1,1]:
            d = diags(s*rng.uniform(-1,1,size=h**4)/h)
            T = (A.T@d@A).tocsr()
            assert np.linalg.norm(T.data)<=q+1.e-10
        # The unconstrained per-entry argument can lose one power of h.
        print("h, Hessian HS, HS/h, largest allowable absolute cell norm",
              h,q,q/h,h*h)


def powers():
    # tau>0 fixed, a=1/4-tau, b=5/12.
    for k in [20,100,200,1000]:
        eps = Q(1,k)
        a,b = Q(1,4)-eps,Q(5,12)
        assert a+b==Q(2,3)-eps
        assert 2*a<Q(1,2) and b+a/3<Q(1,2)
        assert b-1+2*a<0 and b-2+6*a<0
        assert b-1+4*a>0  # preliminary supremum estimate fails
        assert 2*(a+b)-1>0  # direct bare score estimate also fails
    print("critical margins verified with rational powers")


if __name__=="__main__":
    lift()
    score()
    fourth()
    powers()
