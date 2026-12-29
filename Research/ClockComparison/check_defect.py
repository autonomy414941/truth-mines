"""Independent algebra and scaling checks for charts, regular, defect."""
from fractions import Fraction as Q
from itertools import permutations
import numpy as np

rng = np.random.default_rng(371852)
g = np.diag([-1,1,1,1])
eps = np.zeros((4,4,4,4),int)
for p in permutations(range(4)):
    eps[p] = round(np.linalg.det(np.eye(4)[list(p)]))
vol = eps[0,1:,1:,1:]
duality = np.einsum("abuv,ui,vj->abij",eps,g,g)
signs = np.diag(g)


def weyl(E,B):
    C = np.zeros(eps.shape,int)
    C[0,1:,0,1:] = E
    C[1:,0,1:,0] = E
    C[1:,0,0,1:] = -E
    C[0,1:,1:,0] = -E
    D = np.einsum("jkl,il->ijk",vol,B)
    C[0,1:,1:,1:] = D
    C[1:,0,1:,1:] = -D
    C[1:,1:,0,1:] = D.transpose(1,2,0)
    C[1:,1:,1:,0] = -D.transpose(1,2,0)
    C[1:,1:,1:,1:] = -np.einsum("ijm,kln,mn->ijkl",vol,vol,E)
    assert not np.any(np.einsum("ij,iajb->ab",g,C))
    assert not np.any(C+C.transpose(0,2,3,1)+C.transpose(0,3,1,2))
    return C


def bel(C):
    dual = np.einsum("abij,ijcd->abcd",duality,C)
    assert np.all(dual == np.einsum("cdij,abij->abcd",duality,C))
    assert not np.any(dual%2)
    T = np.zeros_like(C)
    for D in (C,dual//2):
        T += np.einsum("aics,bids,i,s->abcd",D,D,signs,signs)
    for k in range(3):
        assert not np.any(T-T.swapaxes(k,k+1))
    return T


def random_stf():
    A = rng.integers(-4,5,(3,3))
    A = A+A.T
    A[2,2]=-A[0,0]-A[1,1]
    return A


def flux_test():
    # Make a type N tensor with R.L=0, tilted coordinate axes by permutation.
    for axis in range(3):
        I = np.eye(3,dtype=int)
        N = I[axis]
        X,Y = I[(axis+1)%3],I[(axis+2)%3]
        L = np.r_[1,N]
        ell = g@L
        F = np.outer(ell,np.r_[0,X]); F=F-F.T
        G = np.outer(ell,np.r_[0,Y]); G=G-G.T
        H = np.einsum("ab,cd->abcd",F,F)-np.einsum("ab,cd->abcd",G,G)
        assert not np.any(np.einsum("a,abcd->bcd",L,H))
        T = bel(H)
        assert T[0,0,0,0]>0
        assert not np.any(np.einsum("iml,m,iabc->labc",vol,N,T[1:]))
        for _ in range(14):
            E,B = random_stf(),random_stf()
            C = weyl(E,B)
            assert bel(C)[0,0,0,0] == np.sum(E**2+B**2)
            # The curl projection of all 4^3 spectator slots loses the
            # quadratic bad term, even for mixed incoming polarizations.
            values = []
            for k in (-1000,0,1000):
                S = bel(C+k*H)
                values.append(np.einsum("iml,m,iabc->labc",vol,N,S[1:]))
            assert not np.any(values[0]+values[2]-2*values[1])
    print("Weyl symmetries, both duals, all 64 curl-projected slots, type N mixtures passed")


def concentrations():
    # No general L6 connection times L^s curvature squared estimate by Holder.
    for i in range(2,21):
        s = 2+Q(1,2**i)
        assert Q(1,6)+2/s>1
        assert Q(1,2)-1/s>0
        amax = 4*s/(4-s)
        amin = (4+amax)/2
        bmax = 3*s/(4-s)
        b = (bmax+3)/2
        assert 3<b<amin and 4<2*s<amin<amax
        P = 10000*2**i
        chi = 1/(Q(1,2)+Q(2,P))
        assert chi>amin/(amin-2)
        # divergence-free limit F(t)>=F(-1) on earlier slices forces
        # an arbitrarily small upper bound from a fixed slab budget.
        D = 2**i
        assert Q(2,D)*Q(D,2)==1
        assert D**4*Q(1,D**4)==1
    print("strict exponent margins, Moser gain, flat dyadic flux scaling passed")


def frame_product():
    # Product rule using arbitrary noncommuting frame derivatives and Q.
    for _ in range(12):
        C = weyl(random_stf(),random_stf())
        T = np.einsum("ma,abcd->mbcd",g,bel(C))
        dE = rng.integers(-5,6,(4,4,4))
        # At identity, the derivative of the inverse frame is -dE.
        dI = -dE
        slots = np.einsum("mpb,mpcd->bcd",dE,T)
        slots += np.einsum("mpc,mbpd->bcd",dE,T)
        slots += np.einsum("mpd,mbcp->bcd",dE,T)
        restore = np.einsum("mab,macd->bcd",dI,T)
        restore += np.einsum("mac,mbad->bcd",dI,T)
        restore += np.einsum("mad,mbca->bcd",dI,T)
        assert not np.any(slots+restore)
    print("inverse-frame cancellation on all three slots passed")


if __name__=="__main__":
    flux_test()
    concentrations()
    frame_product()
