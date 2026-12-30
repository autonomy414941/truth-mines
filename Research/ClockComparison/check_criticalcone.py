"""Checks of the cancellations and the chart step in criticalcone.tex."""
import numpy as np
from numpy.linalg import norm
from fractions import Fraction as Fr
from itertools import permutations

rng = np.random.default_rng(41700312)
eta = np.diag([-1.,1.,1.,1.])
I = np.eye(4)
vol = np.zeros((4,4,4,4))
for perm in permutations(range(4)):
    vol[perm] = round(np.linalg.det(I[list(perm)]))
star = np.einsum("abij,ik,jl->abkl",vol,eta,eta)/2


def symmetric():
    x = rng.normal(size=(4,4))
    return (x+x.T)/2


def two():
    x = rng.normal(size=(4,4))
    return x-x.T


def maxstress(F,G,m):
    z = (F@m@G.T+G@m@F.T)/2
    return z-np.linalg.inv(m)*np.sum(m*z)/4


def exterior(z,x):
    return np.outer(z,x)-np.outer(x,z)


def ric(z,h,m):
    d = h@m@z-z*np.sum(h*m)/2
    return (np.outer(d,z)+np.outer(z,d)-(z@m@z)*h)/2


def symbol_tests():
    largest = 0.
    for _ in range(550):
        J = I+.03*rng.normal(size=(4,4))
        inv = np.linalg.inv(J)
        m = inv@eta@inv.T
        u,_ = np.linalg.qr(rng.normal(size=(3,3)))
        k = inv@np.r_[1.,u[:,0]]
        l = inv@np.r_[1.,-u[:,0]]/2
        metric = J.T@eta@J
        assert abs(k@metric@l+1)<1.e-14
        v,w = J.T@np.r_[0.,u[:,1]],J.T@np.r_[0.,u[:,2]]
        assert abs(v@m@w)<1.e-14
        h = symmetric()
        z = rng.normal(size=4)
        z /= norm(z)
        P = I-np.outer(z,z)
        assert norm(ric(z,h,m)-ric(z,P@h@P,m))<1.e-13
        assert norm(2*P@ric(z,h,m)@P+(z@m@z)*P@h@P)<1.e-13
        A = rng.uniform(.75,1.5)
        z0 = A*metric@k
        assert abs(2*l@ric(z0,h,m)@k+A**2*k@h@k)<1.e-13
        for s in [.04,.002,1.e-5]:
            z = z0+rng.uniform(-2,2)*s**3*(metric@l)+s*(v+w)
            residual = abs(k@h@k+2*l@ric(z,h,m)@k/A**2)
            largest = max(largest,residual/(s*norm(h)))
            assert residual < 14*s*norm(h)
        v1,v2 = rng.normal(size=(2,2))
        F = exterior(z0,v1[0]*v+v1[1]*w)
        G = exterior(z0,v2[0]*v+v2[1]*w)
        assert norm(z0@m@F) < 1.e-13
        T = maxstress(F,G,m)
        assert norm(T-(v1@v2)*np.outer(z0,z0))<1.e-12
    print("550 tilted null frames, projection, primitive, stress. Worst ratio",largest)


def maxwell():
    for _ in range(430):
        f,h = two(),two()
        df = np.einsum("abij,ij->ab",star,f)
        dh = np.einsum("abij,ij->ab",star,h)
        q = (f@eta@h.T+h@eta@f.T+df@eta@dh.T+dh@eta@df.T)/2
        assert norm(q-2*maxstress(f,h,eta))<1.e-13
        # Differential Maxwell divergence identity on an arbitrary jet.
        d = np.stack([two() for j in range(4)])
        curl = d+d.transpose(1,2,0)+d.transpose(2,0,1)
        div = np.einsum("ai,aib->b",eta,d)
        lhs = 2*np.einsum("ab,abc->c",eta,np.stack([maxstress(f,v,eta) for v in d]))
        rhs = f@eta@div-.5*np.einsum("ij,bij->b",eta@f@eta,curl)
        assert norm(lhs-rhs) < 1.e-12
    print("430 dual and differential Maxwell identities")


def piola():
    def flux(A):
        D = np.linalg.inv(A)
        return np.linalg.det(A)*(D@D.T)@eta@D
    for _ in range(500):
        z,a = rng.normal(size=(2,4))
        D = np.outer(a,z)
        d = (flux(I+1.e-5*D)-flux(I-1.e-5*D))/(2.e-5)
        f = eta@a
        target = -(z@z)*f-z*(z@f)
        assert norm(z@d-target)<3.e-6*max(1.,norm(target))
    print("500 Jacobian flux variations and Euclidean Lame symbols")


def resonance_and_powers():
    # Three nearly null frequencies summing to zero, including
    # highly unequal and nearly cancelling pairs.
    for _ in range(1900):
        Q,_ = np.linalg.qr(rng.normal(size=(3,3)))
        r,s = np.exp(rng.uniform(-3,3,2))
        s *= rng.choice([-1.,1.])
        phi = np.exp(rng.uniform(-12,-1))
        n = np.r_[1.,Q[:,0]]
        m = np.r_[1.,Q[:,0]*np.cos(phi)+Q[:,1]*np.sin(phi)]
        z = r*n+s*m
        dot = np.sum((n[1:]-m[1:])**2)
        assert abs(z@eta@z+r*s*dot)<1.e-11
        mu = abs(z@eta@z)/norm(z)**2
        ratio = max(norm(r*n),norm(s*m),norm(z))/min(norm(r*n),norm(s*m),norm(z))
        assert dot <= 2*mu*ratio**2+1.e-12
    for C in [10,100,10000]:
        # Treat every power cost in the tail by the same larger exponent.
        sigma = Fr(1,64*C)
        beta = sigma/(4*C)
        delta = beta/(4*C)
        assert min(sigma,beta,delta)>0
        assert 2*C*sigma<Fr(1,4)
        assert C*beta<sigma and C*delta<beta and C*(delta+beta)<1
    for _ in range(1000):
        u,s = rng.uniform(1,2),rng.uniform(3,4)
        v = rng.uniform(1.01,1.5)
        d = v+rng.uniform(.01,1)
        assert d*s-d*u-v*(s-u) >= d-v-1.e-13
    print("1900 null triples, nested parameter choices, 1000 moving ball margins")


def dual_ellipsoid():
    for _ in range(420):
        q = np.eye(3) + .13*symmetric()[:3,:3]
        q = q.T@q
        N = rng.uniform(.8,1.3)
        shift = .12*rng.normal(size=3)
        if shift@q@shift >= .9*N**2:
            continue
        A = np.eye(4)
        A[1:,0] = shift
        g = A.T@np.diag([-N*N,0.,0.,0.])@A
        g += A[1:,:].T@q@A[1:,:]
        # dt-b dx is null iff (1+b.shift)^2/N^2=b.q^-1 b.
        L = N*N*np.linalg.inv(q) - np.outer(shift,shift)
        center = np.linalg.solve(L,shift)
        radius = np.sqrt(1+shift@center)
        v = rng.normal(size=3)
        u = np.linalg.solve(L,v)
        b = center-radius*u/np.sqrt(v@u)
        t = b@v
        assert t<0
        e,dual = np.r_[t,v],np.r_[1.,-b]
        assert abs(e@g@e)<1.e-10
        assert abs(dual@np.linalg.inv(g)@dual)<1.e-10
    print("420 ADM dual ellipsoids and past null steps")


if __name__ == "__main__":
    symbol_tests()
    maxwell()
    piola()
    resonance_and_powers()
    dual_ellipsoid()
