"""Flat holonomies versus a vanishing final-to-bare precision ratio."""
from itertools import product
from math import log, pi
import numpy as np
from scipy.linalg import block_diag
from scipy.special import logsumexp
from stencil import check, E
from flux_checks import dagger
from gaussian_checks import symbol
from jets_checks import res, one_step, test_form, precision


def exact_shell():
    for q in [np.zeros(4), np.array([.35,0.,0.,0.]), np.array([.7,1.2,2.3,-.01])]:
        ps, full, straight = one_step(q)
        C, S = np.hstack(full), np.hstack(straight)
        U = np.kron(np.exp(1j*res@ps.T)/4.,np.eye(4))
        free = np.ones(64,bool)
        for x in res:
            if any(x):
                d = max(i for i,j in enumerate(x) if j)
                free[4*np.dot(x-E[d],[8,4,2,1])+d] = False
        I = dagger(U)[:,free]
        W = block_diag(*(test_form(p,'curl') for p in ps))
        def integrate(lam):
            P = dagger(I)@(W+lam*dagger(C)@C)@I
            Y = C@I
            H = lam*(np.eye(4)-lam*Y@np.linalg.solve(P,dagger(Y)))
            return np.linalg.slogdet(P)[1]-4*log(lam),H
        base, H = integrate(8.)
        check(np.linalg.matrix_rank(H,tol=1.e-10)==(3 if np.linalg.norm(q)>0 else 0),
              'flat charged rank')
        for lam in [4., .5, .05, .005]:
            delta = 1./lam-1./8.
            ans, h = integrate(lam)
            R = np.eye(4)+delta*H
            check(abs(ans-base-np.linalg.slogdet(R)[1]) < 2.e-8,'zero-mode determinant formula')
            check(abs(h-np.linalg.solve(R,H)).max() < 1.e-10,'zero-mode covariance formula')
        # A noise at the input cannot be propagated by the straight
        # map on all links. Its difference is longitudinal at the output.
        err = np.linalg.norm(C@dagger(C)-S@dagger(S))
        projected = H@(C@dagger(C)-S@dagger(S))@H
        check(np.linalg.norm(projected)<1.e-11,'noise projection')
        if np.linalg.norm(q) > 0.:
            check(err>1.e-6,'unprojected noise foil')
    print('full tree determinant at zero, axial and general momenta passed')


def law():
    # Arbitrary positive mixture of final draw densities, including an
    # even mixture with widely separated preferred shifts.
    rng = np.random.default_rng(615)
    d, kappa = 44, 7.
    a = rng.uniform(-1,1,size=(40,d,2))
    a /= np.maximum(1.,np.linalg.norm(a,axis=-1,keepdims=True))
    x,y = kappa*a.sum(axis=1).T
    z = 80*rng.normal(size=len(x))
    x,y,z = (np.concatenate(t) for t in [(x,x),(y,-y),(z,z)])
    def logdensity(t):
        return logsumexp(z+x*np.cos(t)+y*np.sin(t))
    w = logdensity(0.)
    for t in np.linspace(-pi,pi,401):
        p = z+x*np.cos(t)+y*np.sin(t)
        p = np.exp(p-logsumexp(p))
        v = -x*np.sin(t)+y*np.cos(t)
        g = -x*np.cos(t)-y*np.sin(t)
        h = p@g+p@(v*v)-(p@v)**2
        check(abs(h) <= kappa*d+(kappa*d)**2,'log Hessian bound')
        check(abs(logdensity(t)-w) <= 2*kappa*d*abs(np.sin(t/2))+1.e-11,'oscillation')
        check(abs(logdensity(t)-logdensity(-t)) < 1.e-10,'even pin')
    print('positive mixture bound for exact terminal density passed')


def volume():
    # Finite periodic toron, sum over all modes of an exact fixed
    # centered reference Hessian and an added white link variance.
    N = 3
    modes = [2*pi*np.array(x)/N for x in product(range(N),repeat=4)]
    def symbols(t):
        out = []
        for r in modes:
            q = (r + np.array([2*t,0.,0.,0.])+pi)%(2*pi)-pi
            if np.linalg.norm(q)<1.e-15:
                out.append(np.zeros(3))
            else:
                out.append(np.linalg.eigvalsh(precision(symbol(q,4)[0],q))[1:])
        return np.array(out)
    base = symbols(0.)
    generic = symbols(.19)
    center_left = symbols(pi/N)
    check(np.count_nonzero(base > 1.e-9) == 3*(N**4-1),'trivial rank')
    check(np.count_nonzero(generic > 1.e-9) == 3*N**4,'noncentral rank')
    check(np.count_nonzero(center_left > 1.e-9) == 3*(N**4-1),'central rank')
    def D(U,A):
        return np.log1p(A*U).sum()-np.log1p(A*base).sum()
    c0 = np.log(generic).sum()-np.log(base[1:]).sum()
    x = .6
    for A in [1.e2,1.e4,1.e6,1.e8]:
        d = D(generic,A)
        err = d-3*log(A)-c0
        c1 = (1./generic).sum()-(1./base[1:]).sum()
        c2 = .5*((1./generic**2).sum()+(1./base[1:]**2).sum())
        check(abs(err-c1/A) <= c2/A**2+3.e-11,'rank logarithm through next order')
        check(abs(D(center_left,A)) < 1.e-9,'central holonomy foil')
        y = D(symbols(x/np.sqrt(A)),A)
        g = 3*log(1+4*x*x)
        check(abs(y-g)<40./A,'crossover profile')
        eps = 1.e-3/np.sqrt(A)
        curv = 2*D(symbols(eps),A)/eps**2/A
        check(abs(curv-24.) < 16./A+.001,'susceptibility with nonzero modes')
        curv0 = 2*np.log1p(A*symbols(eps)[0]).sum()/(eps**2*A)
        check(abs(curv0-24.) < .001,'isolated zero-mode susceptibility')
        print('A, log residue, crossover and normalized curvature',
              A,round(err,8),round(y,8),round(curv,7))


def running():
    # A backward precision profile kappa_{K-1-ell}=gamma*(b+ell).
    gamma, b = 8., 12.
    for K in [1,2,4,8,16,32,128,512]:
        B = K+b
        ref = 16.
        w = sum(4.**(-l)*(B/(gamma*(b+l))-1./ref) for l in range(K))
        limit = sum(4.**(-l)/(gamma*(b+l)) for l in range(1000))
        check(0. < w/B < limit,'positive added variance')
        check(abs(w/B-limit) <= 1./B,'running zero mode scale')
    print('zero-momentum W/B and limit', round(w/B,8),round(limit,8))



def growing():
    # Scalarized Maxwell transverse determinant on a growing torus.
    # At radii c/L^2 the full sum can be compared with its p=0 term
    # without subtracting two large sums of logarithms.
    for L in [3,5,8,12,16,20,24]:
        t = .5/L**2
        A = L**7
        u = 2*pi*np.arange(L)/L
        s = (2*np.sin(u/2))**2
        b = s[:,None,None]+s[None,:,None]+s[None,None,:]
        p0 = 3*log(1+4*A*t*t)
        total = 0.
        for i,p in enumerate(u):
            plus, minus = [4*np.sin(p/2+d*t)**2 for d in [1,-1]]
            d1 = (plus-s[i])/(1./A+s[i]+b)
            d2 = (minus-s[i])/(1./A+s[i]+b)
            total += 1.5*(np.log1p(d1)+np.log1p(d2)).sum()
        check(abs(total-p0)<2.,'growing toron versus zero mode')
        check(abs(total-3*log(A/L**4))<2.,'divergent log in growing volume')
        check(.5*8.*L**4*t*t <= 1.00001,'exact one-sided bound')
        print('L, reference shift, zero-mode prediction, exact upper',
              L,round(total,6),round(p0,6),1.)
    # Exponential polymer tails with any fixed polynomial prefactor
    # cannot carry a winding discrepancy on this sequence.
    for L in [1024,4096,16384]:
        B = L**7
        check(4*log(L)+2*log(B)-L/4 < -40, 'polynomial prefactor foil')

if __name__ == '__main__':
    exact_shell()
    law()
    volume()
    running()
    growing()
