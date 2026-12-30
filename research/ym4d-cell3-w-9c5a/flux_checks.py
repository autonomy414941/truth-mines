"""Constant flux and constrained shell determinant checks on the 81-shift map."""
from functools import lru_cache
from itertools import combinations, product
from math import cos, exp, log, pi, sin
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
from stencil import check, adj, average, energy, expq, qmul, unit, OFFSETS, E


def flux(shape, winding=1):
    i, j = np.indices(shape)[:2]
    a = np.zeros(shape+(4,))
    f = 2*pi*winding/(shape[0]*shape[1])
    a[..., 1] = i*f
    a[..., 0] = -shape[0]*f*j*(i == shape[0]-1)
    return a, f


def rho(f):
    p = .5+.5*cos(2*f)*(.5+.5*cos(f/2)**2)
    q = 1.-.25*sin(f/2)**2
    return np.array([p,p,q,q])


def qangles(a):
    return expq(a[...,None]*np.array([1.,0.,0.]))


def uniform():
    for shape in [(4,4,2,2), (8,8,4,4), (8,12,2,4)]:
        a, f = flux(shape)
        u = qangles(a)
        v, _ = flux(tuple(x//2 for x in shape))
        m = average(u)
        check(abs(m-rho(f)[...,None]*qangles(v)).max() < 3.e-13, 'centered uniform means')
        check(abs(energy(u)-np.prod(shape)*(1-cos(f))) < 1.e-10, 'uniform action')
        # Shared translated connectors have no intrinsic difference.
        shared = np.array([cos(f)**2, cos(f)**2, 1., 1.])
        check(abs(shared-rho(f)).max() > 1.e-6, 'independent connector correction')
    for f in [1.e-3, .0002]:
        offset = -3*np.log(rho(f)).sum()/16/f**2
        check(abs(offset-27/64) < 1.e-6, 'normalizer contributes 27/64 per step')
    print('uniform action, mean lengths and missing-normalization foil passed')


def lattice(shape, winding, charged, anti=True):
    a,f = flux(shape, winding)
    a = np.exp(1j*a)
    n = np.prod(shape)
    xs = list(np.ndindex(*shape))
    k = 4*n
    def ix(x):
        return np.ravel_multi_index(tuple(np.asarray(x)%shape), shape)
    def sign(x):
        return (-1.)**(int(x[3])//shape[3]) if anti else 1.
    def ang(x,d):
        return a[tuple(np.asarray(x)%shape)+(d,)]
    def edge(x,d):
        # Ambient derivative j*real + k*imag, or i*w with w complex.
        v = ang(x,d)
        w = np.zeros(k, complex)
        w[4*ix(x)+d] = sign(x)*(v.conjugate() if charged else v)
        return v,w
    def mult(p,q):
        x,u = p
        y,v = q
        return x*y,u*(y.conjugate() if charged else y)+x*v
    def reverse(p):
        x,u = p
        return x.conjugate(), -u if charged else -u.conjugate()
    def transport(v):
        return v*v if charged else 1.
    @lru_cache(None)
    def prefix(x,z):
        r = sum(map(abs,z))
        if not r:
            return 1.,np.zeros(k,complex)
        p,q = 0., np.zeros(k,complex)
        for j,zij in enumerate(z):
            if not zij:
                continue
            h = tuple(z-zij*E[j])
            g = edge(np.asarray(x)+h,j) if zij > 0 else reverse(edge(np.asarray(x)+z,j))
            v,w = mult(prefix(x,h),g)
            p += v/r
            q += w/r
        return p,q
    def connector_mean(x,d):
        p, q = 0., np.zeros(k,complex)
        for z in OFFSETS:
            r = np.asarray(x)+z
            end = tuple(x+2*E[d])
            t = mult(mult(prefix(x,z),mult(edge(r,d),edge(r+E[d],d))),
                     reverse(prefix(end,z)))
            w = 2.**(-4-sum(map(abs,z)))
            p += t[0]*w
            q += t[1]*w
        u = p/abs(p)
        q = q*(u if charged else u.conjugate())/abs(p)
        return p,q if charged else q.real
    G = np.zeros((k,n),complex)
    H = np.zeros((k,k),complex)
    for j,y in enumerate(xs):
        x = np.array(y)
        for d in range(4):
            G[4*j+d,j] -= 1.
            G[4*j+d,ix(x+E[d])] += sign(x+E[d])*transport(ang(x,d))
        for b,c in combinations(range(4),2):
            vertices = [x,x+E[b],x+E[c],x]
            ds = [b,c,b,c]
            A = np.zeros((4,k),complex)
            v = 1.
            for r,(xx,d) in enumerate(zip(vertices,ds)):
                l = ang(xx,d)
                if r >= 2:
                    v *= l.conjugate()
                A[r,4*ix(xx)+d] = sign(xx)*(1. if r<2 else -1.)*transport(v)
                if r < 2:
                    v *= l
            J = np.full((4,4), v.real, complex)
            if charged:
                J += 1j*v.imag*np.sign(np.arange(4)[:,None]-np.arange(4))
            H += A.conj().T@J@A
    if min(shape) % 2 or any(t%2 for t in shape):
        return H,G,None
    cs = tuple(t//2 for t in shape)
    fr = np.ones(k,bool)
    retain = []
    C = np.zeros((4*np.prod(cs),k),complex)
    lens = np.empty(len(C))
    for j,z in enumerate(np.ndindex(*cs)):
        x = 2*np.array(z)
        retain.append(ix(x))
        for b in product((0,1),repeat=4):
            if any(b):
                d = max(i for i in range(4) if b[i])
                fr[4*ix(x+b-E[d])+d] = False
        for d in range(4):
            p,q = connector_mean(tuple(x),d)
            lens[4*j+d], C[4*j+d] = abs(p), q
    return H,G,(C,lens,fr,retain)


def dagger(x):
    return x.conj().T


def logdet(a):
    sign, val = np.linalg.slogdet(a)
    check(abs(sign-1) < 1.e-7, 'positive determinant')
    return val


def action(H,G):
    return .5*logdet(H+G@dagger(G))-logdet(dagger(G)@G)


def gauges():
    shape = (4,4,2,2)
    rng = np.random.default_rng(372)
    for winding in [0,1]:
        for charged in [False,True]:
            H,G,(C,rho0,fr,ret) = lattice(shape,winding,charged)
            cshape = tuple(t//2 for t in shape)
            _,g,_ = lattice(cshape,winding,charged)
            _,f = flux(shape,winding)
            check(abs(rho0.reshape(-1,4)-rho(f)).max() < 1.e-12, 'lengths')
            check(abs(H@G).max() < 1.e-11, 'Wilson Hessian Ward')
            check(abs(C@G-g@np.eye(len(G.T))[ret]).max() < 1.e-11,'derivative Ward')
            R = 8.*np.diag(rho0)
            Cf = C[:,fr]
            A = H[fr,:][:,fr]+dagger(Cf)@R@Cf
            U = R-R@Cf@np.linalg.solve(A,dagger(Cf)@R)
            check(abs(U@g).max() < 1.e-10, 'output Ward')
            shell = .5*(logdet(A)-logdet(R))
            diff = action(H,G)-action(U,g)
            check(abs(shell-diff) < 2.e-8, 'Faddeev-Popov determinant identity')
            incorrect = .5*(logdet(H+G@dagger(G))-logdet(U+g@dagger(g)))
            check(abs(shell-incorrect) > 1., 'missing ghost counterexample')
            print('winding, charged, shell, gauge residual, missing ghost',
                  winding, charged, round(shell,8), round(diff-shell,11), round(incorrect-shell,8))
            # Independent derivative check from the full nonlinear kernel
            # on the doubled untwisted cover, against the anti-periodic mode.
            a,_ = flux(shape,winding)
            vv = np.zeros(shape+(4,3))
            if charged:
                vv[...,1:] = rng.normal(size=shape+(4,2))
            else:
                vv[...,0] = rng.normal(size=shape+(4,))
            u = np.concatenate([qangles(a)]*2,axis=3)
            v = np.concatenate((vv,-vv),axis=3)
            eps = 2.e-5
            y = unit(average(u))
            w0 = vv[...,1]+1j*vv[...,2] if charged else vv[...,0]
            expdir = (C@w0.ravel()).reshape(cshape+(4,))
            hess = np.vdot(w0.ravel(),H@w0.ravel()).real
            xs = [qmul(expq(i*eps*v),u) for i in [1,-1]]
            ys = [unit(average(y0)) for y0 in xs]
            yy = qmul((ys[0]-ys[1])/(2*eps),adj(y))[:,:,:,:1,:,:]
            direct = yy[...,2]+1j*yy[...,3] if charged else yy[...,1]
            check(abs(direct-expdir).max() < 2.e-7,'charged centered tangent')
            val = (energy(xs[0])+energy(xs[1])-2*energy(u))/(2*eps**2)
            check(abs(val-hess) < 1.e-4*max(1., abs(hess)), 'charged Wilson curvature Hessian')


def cylinder(N, ghost=True):
    # Scalar magnetic resolvent coefficient after integration by parts.
    # Three continuous axes and one antiperiodic finite axis.
    s = 4*np.sin(pi*(np.arange(N)+.5)/N)**2
    def f(t):
        if t < -24:
            return 0.
        u = exp(t)
        i0,i1 = ive(0,2*u),ive(1,2*u)
        sc = (1 if ghost else 2)/6*i1*i1*i0
        return 16*u*u*(sc-2*i0**3)*np.mean(np.exp(-u*s))
    return quad(f, -24, 2*log(N)+4, epsabs=1.e-10, limit=300)[0]


def coefficient():
    good = -11*log(2)/(3*pi*pi)
    for N in [8,16,32,64,128,256,512]:
        delta = cylinder(N)-cylinder(N//2)
        miss = cylinder(N,False)-cylinder(N//2,False)
        print('antiperiod, correct slope, no ghost',N,round(delta,10),round(miss,10))
        check(abs(delta-good) < 8./(N*N), 'cylinder converges to one-loop shift')
    check(abs(delta-good) < 6.e-6 and abs(miss-good) > .015, 'asymptotic normalization')


if __name__ == '__main__':
    uniform()
    gauges()
    coefficient()
