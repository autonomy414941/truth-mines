"""Interpolation, color contraction and background-stiffness tests."""
from math import log, sin, sqrt
import numpy as np
from scipy import sparse as sp
from scipy.special import ive
import mpmath as mp
from stencil import check


def prolong(n,d):
    # d=2^r, same longitudinal component on both halves, multilinear transverse.
    i = np.arange(n)
    q = n//d
    a = sp.csr_matrix((np.ones(n),(i,i//d)),shape=(n,q))
    b = sp.csr_matrix((1.-i%d/d,(i,i//d)),shape=(n,q))
    b += sp.csr_matrix((i%d/d,(i,(i//d+1)%q)),shape=(n,q))
    return sp.kron(sp.kron(a,b,format='csr'), sp.kron(b,b,format='csr'),format='csr')/d


def rows():
    rng = np.random.default_rng(729)
    for n in [2,4,8,16]:
        ps = []
        for k in range(n.bit_length()):
            d = 2**k
            P = prolong(n,d)
            ps.append(P)
            rn = np.sqrt(P.multiply(P).sum(axis=1).A.ravel())
            check(np.max(rn) <= 1./d+1.e-13, 'row second norm')
            check(abs(P.sum(axis=0).A.max()-d**3) < 1.e-10, 'column sum')
            check(abs(np.linalg.norm(P@np.ones(P.shape[1]))/np.sqrt(P.shape[1])-d)<1.e-10,
                  'sharp second-norm growth')
            # Worst accumulated transport phase in a row of the product.
            eps = .01
            delta = abs(np.exp(1j*eps*(d-1)/n)-1)*P
            check(np.linalg.norm(delta.data) <= eps*n*(1.+1.e-10), 'transport Frobenius bound')
        w = rng.normal(size=n**4)
        w /= np.linalg.norm(w)
        A = sp.diags(w,format='csr')
        peak = 0.
        for P in ps:
            for Q in ps:
                val = np.linalg.norm((P.T@A@Q).data)
                peak = max(peak,val)
                check(val <= 1.+1.e-10,'opposite-side scale split')
        v = np.full(n**4,1./n)
        # Both coarsest rows can attain order n in the Hessian derivative.
        val = np.linalg.norm((ps[-1].T@sp.diags(v)@ps[-1]).data)
        check(abs(val-n)<1.e-8, 'absolute row-trace scale')
        print('n, normalized peak and constant-mode cost', n, round(peak,8), val)


def colors():
    for m in [2,4,16,64,256,4096,65536]:
        x = .025
        a = x/m
        R = np.array([[1,0,0],[0,np.cos(a),-np.sin(a)],[0,np.sin(a),np.cos(a)]])
        cross = np.array([[0.,0.,0.],[0.,0.,-1.],[0.,1.,0.]])
        check(abs(np.trace(cross)) < 1.e-14, 'invariant vector vanishes')
        part = m**3*np.trace(cross@R)
        check(abs(part+2*m**3*sin(a)) < 1.e-8*max(1.,abs(part)), 'rotation contraction')
        check(1.99*x*m**2 < abs(part) <= 2.001*x*m**2, 'rank paid at half power')
        # A scalar tensor and a changed test displacement would have
        # much larger cost before the invariant contraction is removed.
        check(m**3*np.trace(R) > 2*m**3, 'unsubtracted color foil')
    print('zero contraction for any tested vector and sharp m^2 scaling passed')


def amplitude():
    def lg(t):
        return -log(2*ive(1,t)/t)
    for lam in [1.,4.,8.,16.]:
        for B in [10.,1.e2,1.e4,1.e6,1.e7]:
            for r in [.5,.87,.999,1.]:
                d = lg(lam*B)-lg(lam*B*r)+1.5*log(r)
                check(abs(d)*B < 1.,'uniform log-amplitude expansion')
    print('finite precision Bessel remainder passed')


def calibration():
    mp.mp.dps = 255
    for k in [2,4,8,16,32,48]:
        m = mp.mpf(2)**k
        B = m**8
        F = 1/m
        tree = B*m**4*(1-mp.cos(F/m**2))
        raw = 2*tree/F**2-B
        check(abs(raw/m**2+mp.mpf(1)/12) < mp.mpf('.00001'), 'tree bias')
        c = mp.mpf(11)/(3*mp.pi**2)
        target = B-c*mp.log(m)
        mock = tree-c*mp.log(m)*F**2/2+mp.mpf('.8')*F**4
        approx = B+2*(mock-tree)/F**2
        check(abs(approx-target) < 2*F**2, 'subtracted tree plus one-loop background')
    for k in range(1,25):
        err = sum(16.**d*(4.**(-d-1))**4 for d in range(k))
        check(err < .005, 'quartic flux sum')
    print('large classical finite-difference bias and its exact removal passed')


if __name__ == '__main__':
    rows()
    colors()
    amplitude()
    calibration()
