"""Pointwise checks for the terminal constraint estimates in topdata.tex."""
from fractions import Fraction as F
import itertools
import numpy as np

rng = np.random.default_rng(370840)
eta = np.diag([-1.,1.,1.,1.])


def symmetric(n):
    X = rng.normal(size=(n,n))
    return (X+X.T)/2


def gauss_simons():
    # Test the commutator on a general second form, in an orthonormal frame.
    worst = 0.
    for _ in range(702):
        k = symmetric(3)
        tr = np.trace(k)
        # The ambient tensor drops out when computing the cubic part.
        r = -np.einsum('ac,bd->abcd', k,k)+np.einsum('ad,bc->abcd', k,k)
        ric = np.einsum('abad->bd',r)
        lhs = -np.einsum('daab,dc->bc',r,k)-np.einsum('dcab,ad->bc',r,k)
        rhs = np.sum(k*k)*k-tr*(k@k)
        worst = max(worst,np.linalg.norm(lhs-rhs))
        assert abs(np.trace(ric)-np.sum(k*k)+tr**2)<1.e-13
        assert np.linalg.norm(ric@k-np.einsum('dcab,ad->bc',r,k)-rhs)<1.e-13
    assert worst < 1.e-13
    print("Gauss scalar and Simons commutators, max error",worst)


def normal_jet():
    for _ in range(310):
        A = np.eye(3)+symmetric(3)*.15
        q = np.eye(3)+symmetric(3)*.15
        q = q.T@q
        N = np.exp(rng.normal()*.3)
        b = rng.normal(size=3)
        J = np.zeros((4,4))
        J[0,0] = N
        J[1:,0] = A@b
        J[1:,1:] = A
        Adm = np.eye(4)
        Adm[0,0] = 1
        Adm[1:,0] = b
        g = np.zeros((4,4))
        g[0,0] = -N**2
        g[1:,1:] = A.T@q@A
        h = np.zeros((4,4))
        h[0,0] = -1
        h[1:,1:] = q
        assert np.linalg.norm(J@np.r_[1.,-b]/N-np.eye(4)[0])<1.e-13
        assert np.linalg.norm(J.T@h@J-Adm.T@g@Adm)<1.e-13
    print("normalization of 310 random lapse, shift and spatial chart jets")


def surface_sources():
    # The derivative jump is purely temporal, from spatial block matching.
    def singular(X):
        Y = np.zeros((4,4,4))
        Y[0] = X
        dg = (Y.transpose(1,0,2)+Y.transpose(1,2,0)-Y)/2
        conn = np.einsum('ae,ebc->abc',eta,dg)
        return conn[0]-np.outer(np.einsum("aab->b",conn),np.eye(4)[0])
    L = []
    for i,j in itertools.combinations_with_replacement(range(4),2):
        X = np.zeros((4,4))
        X[i,j] = X[j,i] = 1.
        R = singular(X)
        if i == 0:
            assert not np.any(R)
        else:
            L.append(R.ravel())
    assert np.linalg.matrix_rank(L) == 6
    print("Ricci jump map, vanishing on all four gauge columns, rank six")


def annuli():
    for a in [F(1,500),F(1,5),F(1,3),F(49,100),F(1,2)]:
        assert a+F(3,2)>=1+2*a
        d2 = 1+2*a
        k2 = min(3,d2,(1+d2)/2)
        assert k2 == 1+a
        k4 = min(k2-2,0)
        assert (k2+k4)/2==a>0
        assert a+3/F(3,2)-2==a
    for p in [F(3,2),F(2)]:
        assert 1/p-1/F(3)==1/(3*p/(3-p))
    print("critical powers in the constraint and div-curl estimates")


if __name__=="__main__":
    gauss_simons()
    normal_jet()
    surface_sources()
    annuli()
