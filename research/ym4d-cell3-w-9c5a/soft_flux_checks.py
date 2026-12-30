"""Magnetic noise addition and the extra logarithm from running precisions."""
from math import exp, pi, log
from fractions import Fraction
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
from stencil import check
from flux_checks import lattice, dagger, logdet


def magnetic():
    # Actual charged, non-flat Wilson derivative on an antiperiodic cylinder.
    shape = (4,4,2,2)
    rng = np.random.default_rng(612)
    for charged in [False,True]:
        H,_,(C,rho,fr,_) = lattice(shape,1,charged)
        _,d,_ = lattice((2,2,1,1),1,charged)
        Cf = C[:,fr]
        X = H[fr,:][:,fr]
        def integrate(lam):
            R = lam*np.diag(rho)
            P = X+dagger(Cf)@R@Cf
            Z = R-R@Cf@np.linalg.solve(P,dagger(Cf)@R)
            return logdet(P)-logdet(R),Z
        u, Z = integrate(8.)
        # The covariance must include 1/rho, including the neutral component.
        for lam in [4., 1., .5]:
            v,_ = integrate(lam)
            A = 1./lam-1./8.
            W = A*np.diag(1./rho)
            I = np.eye(len(W))
            check(abs(v-u-logdet(I+Z@W))<1.e-9,'magnetic convolution')
            check(abs(v-u-logdet(I+Z*A))>1.e-4,'omit length foil')
        # A general noncommuting positive noise on the same space.
        R = rng.normal(size=Z.shape)+1j*rng.normal(size=Z.shape)
        B = np.eye(len(Z))+R@dagger(R)/len(Z)
        T = Z@B+np.linalg.solve(B,d@dagger(d))
        S = dagger(d)@np.linalg.solve(B,d)
        check(np.linalg.norm(T-d@dagger(d)-Z@B) > .1, 'correct gauge completion differs')
        for A in [.1,1.,10.,100.,1000.]:
            lhs = logdet(np.eye(len(Z))+A*Z@B)
            rhs = logdet(np.eye(len(Z))+A*T)-logdet(np.eye(len(S))+A*S)
            check(abs(lhs-rhs) < 1.e-8, 'noncommuting gauge completion')
            simple = logdet(np.eye(len(Z))+A*(Z@B+d@dagger(d)))-logdet(
                np.eye(len(S))+A*dagger(d)@d)
            # Only one order of multiplication must vanish.
            check(abs(lhs-simple)<1.e-8, 'one-sided completion suffices')
            incorrect = logdet(np.eye(len(Z))+A*(Z@B+d@dagger(d)))-logdet(
                np.eye(len(S))+A*S)
            if A >= 1.:
                check(abs(lhs-incorrect) > .001, 'mismatched gauge factors foil')
        print('charged',charged,'actual magnetic convolution and noncommuting completion passed')


def model(A, ghost_weight=.5):
    # Vector spin and orbital term in the universal part, with scalar
    # lattice s in the entire Brillouin zone. Integrate after using
    # the integration-by-parts formula from the one-loop flux test.
    def heat(t):
        u = exp(t)
        x,y = ive(0,2*u), ive(1,2*u)
        return 16*u*u*exp(-u/A)*((2.-ghost_weight)*y*y*x*x/6-2*x**4)
    return quad(heat, -24, log(A)+5, epsabs=1.e-10, limit=300)[0]


def logmass():
    a = 7/(4*pi*pi)
    b = 11/(6*pi*pi)
    for A in [4,16,256,4096,65536,1048576]:
        ans = (model(2*A)-model(A))/log(2)
        double = (model(2*A,1.)-model(A,1.))/log(2)
        check(abs(ans+a) < .5*(1+log(A))/A, 'extra logarithm')
        print('A, extra slope, full ghost foil, residual',
              A,round(ans,8),round(double,8),round(model(A)+a*log(A),8))
    check(abs(ans+a)<2.e-6 and abs(double+b)<2.e-6 and abs(ans-double)>.008,
          'half ghost coefficient')
    # Exact constants with a common 1/pi^2 removed.
    c = Fraction(11,3)
    d = c*Fraction(51,121)
    hot = Fraction(7,4)
    check(d-hot == Fraction(-9,44), 'sign of logarithmic mismatch')
    print('bare log-log, additional log, remainder in units 1/pi^2',d,hot,d-hot)


def support():
    # Iterated straight noise on a transverse component has l2 norm
    # decay 2^-ell. Retaining connector gradients spoils this estimate.
    from jets_checks import one_step
    p = np.array([.35, 2.6, .71, .41])
    _,C,S = one_step(p)
    a,b = [np.linalg.norm(np.hstack(T),2) for T in [C,S]]
    check(b <= .5 and a > .5,'gradient removal is necessary')
    print('full and straight flat tangent op norms',a,b)
    # Positive profile for which a single high noise shell governs the
    # normalized small-mass scale.
    for k in [1,4,8,16,32,64,1024]:
        B = k+16.
        w = sum(4.**(-i)*(B/(8*(16+i))-1./17.) for i in range(k))
        check(.003*B < w < .011*B, 'physical soft scale')
    # The sign alone does not force a physical negative stiffness:
    # the full determinant is a coefficient, and division by a power
    # of B can still leave terms of the displayed logarithmic size.
    B = 10.**6
    check((B*log(B))/B > 10,'nonuniform coefficient foil')


if __name__ == '__main__':
    magnetic()
    logmass()
    support()
