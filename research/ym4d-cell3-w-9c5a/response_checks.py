"""Small-field response, long-wave inversion and last-draw diagnostics."""
import itertools
import numpy as np
from scipy.integrate import quad_vec, quad
from gaussian_checks import symbol


def scalar_posterior():
    # A nonlinear input energy plus one Gaussian observation. Its score
    # is the *posterior* mean of the last score. Independent quadrature
    # for the partition and the moments tests both derivative formulas.
    lam = 1.7

    def evaluate(a,B):
        def logw(u):
            return -B*(.5*u*u+.45*(np.sin(u)-u)+lam/2*(u-a)**2)
        z = quad(lambda u:np.exp(logw(u)),-2.,2.,epsabs=1e-16)[0]
        def integrand(u):
            s = lam*(a-u)
            return np.exp(logw(u))*np.array([s,s*s])
        t,v = quad_vec(integrand,-2.,2.,epsabs=1e-16,epsrel=1e-12)[0]/z
        return -np.log(z)/B,t,lam-B*(v-t*t)
    sizes = []
    for B in [30,120,480,1920]:
        a = .002
        f0,t0,h = evaluate(0.,B)
        x = np.array([evaluate(j*a,B) for j in [-2,-1,1,2]])
        diff = np.array([1.,-8.,8.,-1.])@x/(12*a)
        assert np.max(abs(diff[:2]-[t0,h]))<8e-10
        err = [(evaluate(e,B)[1]-t0-e*h)/(e*e) for e in [.012,.006,.003]]
        assert .01 < min(abs(np.array(err))) and max(abs(np.array(err)))<.12
        sizes.append(abs(h-lam/(1+lam)))
        print('B, Hessian, errors over displacement squared',B,h,err)
    assert all(b<a/2 for a,b in zip(sizes,sizes[1:]))
    # Uniform curvature at the conditioning point is insufficient if
    # the number of independent determinants per cell is uncontrolled.
    # For E=(1+t)|u|^2/2, derivative log integral divided by -B.
    ratios = [n/2/50/(1+.01) for n in (1,100,10000)]
    assert ratios[-1]>90
    print('Taylor remainder coefficient from free determinant',ratios)


def precision(q,m):
    e,_ = symbol(q,m)
    g = np.expm1(1j*q)
    d = g/e
    return np.diag(1/e)-np.outer(d,d.conj())/np.vdot(g,d)


def hall(q):
    # First-order finite-range self-adjoint correction in a 3D slice.
    z = np.exp(1j*q)
    A = np.zeros((4,4),complex)
    for i,j,k in itertools.permutations(range(3)):
        A[i,j] = (1 if j==(i+1)%3 else -1)*z[i]*(z[k]-1)
    return A*(1+np.prod(z[:3]).conj())/2


def symbol_checks():
    rng = np.random.default_rng(722793)
    lo,hi = np.inf,-np.inf
    err = 0.
    for m in (2,4,8):
        for _ in range(26):
            q = rng.uniform(-np.pi,np.pi,4)*10**rng.uniform(-4,0)
            g = np.expm1(1j*q)
            s = np.linalg.norm(g)**2
            P = np.eye(4)-np.outer(g,g.conj())/s
            A = precision(q,m)
            E = np.linalg.eigvalsh(A/s)
            assert abs(E[0])<1e-12 and E[1]>.08
            lo,hi = min(lo,E[1]),max(hi,E[-1])
            K = np.linalg.inv(A+np.outer(g,g.conj()))
            err = max(err,np.linalg.norm(K@A-P))
            z = np.diag(g+1)
            assert np.linalg.norm(precision(-q,m)-z.conj()@A@z)<1e-10*s
            C = hall(q)
            assert np.linalg.norm(C@g)<2.e-12*s
            assert np.linalg.norm(C-C.conj().T)<1e-12
            assert np.linalg.norm(hall(-q)+z.conj()@C@z)<1.e-12
    assert err<1.e-11
    print('centered transverse eigenvalue ratios and inverse error',lo,hi,err)
    t = .0001
    q = np.array([t,0.,0.,0.])
    g = np.expm1(1j*q)
    s = np.linalg.norm(g)**2
    P = np.eye(4)-np.outer(g,g.conj())/s
    pert = .001
    unperturbed = s*P
    # Nonlocal massive transverse subtraction, and a finite range
    # transverse perturbation missing the inversion symmetry.
    for X in (P,hall(q)):
        v = np.linalg.eigvalsh((unperturbed-pert*X)/s)
        assert v[0]<-8
        print('bad relative spectrum',v)


def rotating_last_score():
    # Independent circular last draws. A moving test correlated with
    # the score can have a mean of order sqrt(n/B), despite unit norm.
    # The Haar-divergence term recovers the full mean.
    for B in (12,48,192):
        def avg(f):
            num = quad(lambda x:f(x)*np.exp(B*(np.cos(x)-1)),-np.pi,np.pi)[0]
            den = quad(lambda x:np.exp(B*(np.cos(x)-1)),-np.pi,np.pi)[0]
            return num/den
        for n in (B,B*100):
            naive = np.sqrt(B*n)*avg(lambda x:np.sin(x)**2)
            div = np.sqrt(n/B)*avg(np.cos)
            assert abs(naive-div)<2.e-10
            if n>B:
                assert naive>9
        print('last-draw moving coefficient mean and divergence',B,naive,div)


if __name__=="__main__":
    scalar_posterior()
    symbol_checks()
    rotating_last_score()
