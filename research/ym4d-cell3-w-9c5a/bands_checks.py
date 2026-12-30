"""Gauge sign, spectral separation, nonlinear rotations and exponent checks."""
import numpy as np
from odd_checks import axes, d, delta, sh, quat, mul


def modes():
    rng = np.random.default_rng(61483)
    n = 12
    # Uniform Euclidean FFT with link bases at the origins.
    v = rng.normal(size=(4,)+(n,)*4+(3,))
    F = lambda a: np.fft.fftn(a,axes=(-5,-4,-3,-2))
    R = lambda a: np.fft.ifftn(a,axes=(-5,-4,-3,-2)).real
    q = 2*np.pi*np.array(np.meshgrid(*([np.fft.fftfreq(n)]*4),indexing='ij'))
    s = np.sum(abs(np.expm1(1j*q))**2,axis=0)[...,None]
    inv = np.divide(1.,s,out=np.zeros_like(s),where=s>0)
    gamma = (-np.expm1(1j*q))[...,None]
    rho = np.linalg.norm(q,axis=0)[...,None]
    def cut(z):
        t = np.maximum(0,np.minimum(1,2-z))
        return t**2*(3-2*t)
    def correct(a,D):
        return -R((1-cut(D*rho))*inv*np.sum(gamma.conj()*F(a),axis=0))
    def grad(f):
        return np.stack([f-sh(f,i) for i in axes])
    h = rng.normal(size=v.shape[1:])
    x = v+1.8*grad(h)
    lam = correct(x,1)
    assert np.max(abs(grad(lam)-R(gamma*F(lam))))<2e-14
    y = x+grad(lam)
    low = R(cut(rho)*F(x))
    high = R((1-cut(rho))*inv*F(delta(d(x))))
    err = np.max(abs(y-low-high))
    assert err<3e-14
    wrong = np.max(abs(x-grad(lam)-low-high))
    assert wrong>3
    print("gradient sign, error and wrong sign error",err,wrong)
    for D in (1.,1.3,2.,3.):
        bleed = np.max(abs(R(cut(D*rho)*F(grad(lam)))))
        print('second cutoff, leakage from previous gauge',D,bleed)
        if D<=1.3:
            assert bleed>.005
        if D>=2:
            assert bleed<1e-12
    # At a tiny field, differentiation of the updated frame must
    # pass the OLD vertical derivative through a low pass.
    assert np.max(abs(h+correct(grad(h),1)-R(cut(rho)*F(h))))<1.e-12
    assert np.linalg.norm(h)>8*np.linalg.norm(h+correct(grad(h),1))
    for t in (.04,.01,.0025,.000625):
        u = quat(t*x)
        z = correct(u[...,1:],1.)
        rot = quat(z)
        ends = np.stack([sh(quat(-z),i) for i in axes])
        out = mul(mul(rot,u),ends)
        err = np.max(abs(out[...,1:]-t*y))
        print('t, nonlinear error/t^2',t,err/t**2)
        assert .02<err/t**2<300.


def rotations():
    errors = []
    for N in (8,64,512,4096):
        # A long potential with a very small first difference.
        q = .05 * np.array([1.,0.,0.])
        v = .05/N*np.array([0.,1.,0.])
        a = mul(mul(quat(q),quat(v)),quat(-q+v))[1:]
        e = np.linalg.norm(a-2*v)
        ratios = (e/np.linalg.norm(v)**2,e/np.linalg.norm(q)/np.linalg.norm(v))
        print('aspect, quadratic-link ratio and mixed ratio',N,*ratios)
        assert .5<ratios[1]<5.
        errors.append(ratios[0])
    assert errors[-1]>4000 and errors[-1]/errors[0]>400


def exponents():
    for sigma in (.501,.62,.68,.72,.74,.749,.74999):
        a = sigma/3
        b = 2*sigma/3
        y = 1/3
        steps = 0
        assert .4<a+b<1 and a<b<.5 and a<.25 and b+2*a<1
        while b+a*y>=.5:
            D = a*(1-y)
            assert -.5+2*D+2*a*y<0 # quadratic score cost
            assert -.5+D+2*a*y<0 # nonlinear gauge cost
            assert D<b
            steps += 1
            y /= 2
        print('sigma, passes, strict final gain',sigma,steps,.5-b-a*y)
    # Endpoint. Two actual error exponents reach zero.
    a,b = .25,.5
    assert 2*a-.5==0 and b+2*a-1==0


if __name__=='__main__':
    modes()
    rotations()
    exponents()
