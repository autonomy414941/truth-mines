"""Checks accompanying coframe.tex and cap.tex. No PDE input."""
from fractions import Fraction as Q
from itertools import product
from math import cosh,sinh,log,exp
import numpy as np
from numpy.linalg import norm

rng = np.random.default_rng(79301)
eta = np.diag([-1.,1.,1.,1.])
K = np.zeros((4,4))
K[0,1] = K[1,0] = 1


def boost(s):
    return np.eye(4)+sinh(s)*K+(cosh(s)-1)*(K@K)


def pure_coordinate():
    # DY=B(f)(I+Kx df). The metric effect is independent of f.
    for la in (.2,.03,.005):
        worst = 0
        for z in rng.normal(size=(300,4)):
            z /= norm(z)
            u = rng.uniform(0,90)
            y = z*exp(-u)
            eps = exp(-100)
            df = -la*y/(y@y+eps**2)
            f = la/2*log((1+eps**2)/(y@y+eps**2))
            A = np.eye(4)+np.outer(K@y,df)
            g = A.T@eta@A
            assert norm(g-eta)<2*la+la**2+1e-12
            assert np.linalg.det(A)>1-la-1e-11
            D = boost(f)@A
            if f < 5:
                assert norm(D.T@eta@D-g)<1e-10
            worst = max(worst,norm(D,2))
        print("lambda, max boost, limiting p threshold",la,worst,4/la)
    # Normalized mean from sphere flux; f(1)=0.
    U = np.vstack([np.eye(4),-np.eye(4)])
    assert np.allclose(4*U.T@U/len(U),np.eye(4))


def maxwell():
    # T_ab with both indices kept in the observing frame.
    def stress(F):
        return F@eta@F.T-eta*np.sum(F*(eta@F@eta))/4
    # For coordinate coefficients, form X^mu_a eta^ab T_bc.
    worst = 0
    for s in (0.,2.,5.,8.,11.):
        X = boost(s)
        # Both null waves saturating degeneracy in opposite directions.
        for sign in (-1.,1.):
            F = np.outer([1.,sign,0.,0.],[0.,0.,1.,0.])
            F = F-F.T
            T = stress(F)
            assert abs(T[0,0]-1)<1e-13
            flux = -(X@eta@T)[0,0]
            assert abs(flux/exp(-s*sign)-1)<1e-5
            assert np.max(abs(X@eta@T))<=flux*(1+1e-5)
        for _ in range(200):
            F,G = rng.normal(size=(2,4,4))
            F -= F.T.copy()
            G -= G.T.copy()
            P = X@eta@stress(F)
            Qm = X@eta@stress(G)
            assert -P[0,0]>=exp(-s)*stress(F)[0,0]*(1-1e-5)
            assert np.max(abs(P))<=-P[0,0]*(1+1e-5)
            M = (X@eta@stress(F+G)-P-Qm)/2
            worst = max(worst,np.max(abs(M))/(-P[0,0]-Qm[0,0]))
    assert worst<=.50001
    print("max mixed stress divided by sum of fluxes",worst)


def exponents():
    for n in range(1,35):
        q = 3+Q(1,2**n)
        s = (3+q)/2
        amax = 4*s/(4-s)
        a = (12+amax)/2
        p = 10000*2**n
        ebar = Q(1,3)-Q(2,p)
        wbar = Q(1,6)+Q(3,2*p)
        assert 1/q+Q(2,p)<1/s
        assert 1-4/amax-Q(8,p)>Q(4,p)
        assert 1/q+Q(4,p)<ebar
        assert Q(1,2*p)+wbar+ebar==Q(1,2)
        assert Q(1,2*p)+2*wbar<Q(1,2)
        assert Q(7,2*p)+2/s<1 and Q(2,p)+ebar+1/s<1
        assert 1/a<Q(1,12) and a<p
        for j in range(24):
            transfer = Q(1,2)**(2*(j+2))*8
            assert transfer == Q(1,2)**(2*j+1)
        delta = Q(1,100*2**n)
        d = 1+20*delta
        assert (1+12*delta)/(1-4*delta)<d
        assert 1+4*delta-2*(delta/10)*2>1+delta
    print("near-endpoint spatial, time, scale and margin inequalities verified")


def cyclic():
    # At a point let G[k,i,j]=partial_k U_ij. Check Korn permutation.
    for k0,i0,j0 in product(range(4),repeat=3):
        G = np.zeros((4,4,4))
        G[k0,i0,j0] = 1
        S = G+G.swapaxes(1,2)
        C = G-G.swapaxes(0,2)
        for i,j,k in product(range(4),repeat=3):
            rhs = S[k,i,j]+S[j,i,k]-S[i,j,k]
            assert rhs-2*G[k,i,j] == C[k,j,i]+C[j,i,k]+C[j,k,i]
    print("row-curl permutation verified on full jet basis")


if __name__ == '__main__':
    cyclic()
    pure_coordinate()
    maxwell()
    exponents()
