#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent tests for The cost of erasing two directions.

Python 3.10+ with NumPy and SciPy. Run with OPENBLAS_NUM_THREADS=1 for
small dense matrices. No input files, no use of Python's optional assertions.
Grid comparisons and quadrature test the formulas, not the infinite estimates.
"""

import json
import math
from fractions import Fraction as Q
from itertools import product
import numpy as np
from numpy.polynomial.hermite import hermgauss
from scipy.special import ive
from scipy.integrate import quad


rng = np.random.default_rng(3642903)
eye3 = np.eye(3)


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def mag(x):
    return np.linalg.norm(x, axis=-1)


def unit(x):
    return x / mag(x)[..., None]


def rm(x):
    return float(np.linalg.norm(x))


def mul(x, y):
    a, b = x[..., 0], x[..., 1:]
    c, d = y[..., 0], y[..., 1:]
    return np.concatenate(((a*c - np.sum(b*d, axis=-1))[..., None],
                           a[..., None]*d + c[..., None]*b + np.cross(b, d)), axis=-1)


def inv(x):
    return x * np.array([1., -1., -1., -1.])


def qexp(v):
    r = mag(v)
    return np.concatenate((np.cos(r)[..., None], np.sinc(r/np.pi)[..., None]*v), axis=-1)


def cross(x):
    return np.swapaxes(np.cross(x[..., None, :], eye3), -1, -2)


def ad(x):
    t = cross(x[..., 1:])
    return eye3 + 2*(x[..., :1, None]*t + t@t)


def character_and_information():
    """Transfer coefficients from Haar integration and one-link scores."""
    worst_ratio = 0.
    errors = []
    bounds = []
    for b in [0.5, 2., 6., 20., 70., 300., 1000.]:
        def moment(f):
            return quad(lambda t: f(t)*np.sin(t)**2*np.exp(b*(np.cos(t)-1)),
                        0, np.pi, epsabs=min(2.e-13, 1.e-12*b**(-1.5)), epsrel=1.e-11, limit=160)[0]
        den = moment(lambda t: 1)
        ew = moment(lambda t: np.cos(t)**2) / den
        # The best matrix at fixed staple axis is scalar by conjugation.
        k = (4*ew-1)/3
        risk = 3*(1-k*k)
        info = b*b*(1-ew)
        lb = 576/(8*info+192)
        require(lb <= risk + 2.e-10 and risk < 3, "information inequality")
        bounds.append([b, risk, lb])
        for j in (1, 2, 3, 6, 9):
            c = moment(lambda t: np.sin(j*t)/(j*np.sin(t)))/den
            errors.append(abs(c-ive(j, b)/ive(1, b)))
        for j in range(2, 22):
            r = (ive(j, b/2)/ive(1, b/2))/(ive(j, b)/ive(1, b))
            require(0 < r < 1, "convolution domination")
            worst_ratio = max(worst_ratio, r)
    require(max(errors) < 1.e-10, "character integration")
    require(abs(bounds[-1][1]/bounds[-1][2]-1) < .01, "one-link asymptotic")
    # A periodic observed line need not have the whole group as stabilizer.
    axes = unit(rng.normal(size=(2, 3)))
    S = np.outer(*axes)
    for _ in range(30):
        U, V = ad(qexp(axes * rng.normal(size=(2, 1))))
        require(rm(U@S@V.T-S) < 1.e-12, "line stabilizers")
    return dict(character_error=max(errors), max_ratio=worst_ratio,
                single_link_at_1000=bounds[-1], surviving_rank=int(np.linalg.matrix_rank(S)))


def rotate_sheet(U, velocities, t):
    g = qexp(t*velocities)
    V = U.copy()
    # Change only the two unobserved directions.
    for a in (0, 1):
        V[..., a, :] = mul(mul(g, U[..., a, :]), inv(np.roll(g, -1, axis=a)))
    return V


def square(U, a, b):
    A = U[..., a, :]
    B = U[..., b, :]
    return mul(mul(A, np.roll(B, -1, axis=a)), inv(mul(B, np.roll(A, -1, axis=b))))


def sheet_and_capacity():
    """Check the variation inside a full nonlinear periodic 4D link array."""
    u = qexp(.12*rng.normal(size=(5, 6, 5, 6, 4, 3)))
    v = np.zeros(u.shape[:-2]+(3,))
    v[1, 2] = unit(rng.normal(size=(5, 6, 3))) * rng.random(size=(5, 6, 1))
    eps = 1.e-3
    left, right = [rotate_sheet(u, v, t) for t in (-eps, eps)]
    for a, b in [(0, 1), (2, 3)]:
        require(np.max(abs(square(u, a, b)[..., 0]-square(right, a, b)[..., 0])) < 2.e-14,
                "hidden gauge or observed plaquette changed")
    worst = 0.
    for a, b in product((2, 3), (0, 1)):
        p = square(u, a, b)
        h = (square(left, a, b)[..., 0]+square(right, a, b)[..., 0]-2*p[..., 0])/(eps*eps)
        d = v - np.einsum("...ij,...j->...i", ad(u[..., a, :]), np.roll(v, -1, axis=a))
        # Each transverse edge may be at either end of the normal edge.
        c = mag(d)**2 + mag(np.roll(d, -1, axis=b))**2
        curved = mag(p-np.array([1., 0., 0., 0.]))**2
        require(np.max(abs(h)-2*c-curved) < 1.e-7, "mixed second variation")
        worst = max(worst, float(np.max(abs(h)/(c+curved+1.e-8))))
    # Exact comparison of a logarithmic profile and the best shell profile.
    # There are 8j+4 edges from the max-norm shell j to j+1.
    rows = []
    for r in [8, 32, 128, 512, 2048, 8192]:
        j = np.arange(r, dtype=float)
        dn = np.log1p(1/(j+1))/np.log(r+1)
        en = np.dot(8*j+4, dn**2)
        minimum = 1/sum(1/(8*j+4))
        require(minimum <= en < 8/np.log(r+1) and minimum > 3/np.log(r+1),
                "logarithmic capacity")
        if r <= 128:
            x = np.arange(-r, r+1)
            w = 1-np.log1p(np.maximum(abs(x), abs(x[:, None])))/np.log(r+1)
            direct = sum(np.sum(np.diff(w, axis=a)**2) for a in range(2))
            require(abs(direct-en)<1.e-12, "shell counting")
        rows.append([r, float(en*np.log(1+r)), float(minimum*np.log(1+r))])
    # Independent exact Cauchy identity for a rational, energy-minimal profile.
    for r in (1, 3, 18, 37):
        z = sum(Q(1, 8*i+4) for i in range(r))
        sl = [Q(1, 8*i+4)/z for i in range(r)]
        require(sum(sl) == 1 and sum((8*i+4)*x*x for i,x in enumerate(sl)) == 1/z,
                "discrete radial minimizer")
    return dict(max_hessian_ratio=worst, profile=rows)


def midpoint():
    """Nonlinear Jacobian, direct Gaussian quadrature and a failure control."""
    nodes, w = hermgauss(180)
    w = w / np.sqrt(np.pi)
    worst = 0.
    b = 3.8
    for x,y,lam in product(np.linspace(-1.1, 1., 5), np.linspace(-.6, .9, 4), [.7, -1.2]):
        z = (x+y)/2 + nodes/np.sqrt(2*b)
        f = np.sin(z) + .2*np.cos(2*z)
        df = np.cos(z) - .4*np.sin(2*z)
        t = lam/(2*b)
        for a,c in [(1,1), (-1,-1), (1,-1)]:
            jac = np.sqrt((1+a*t*df)*(1+c*t*df))
            ratio = np.exp(-b*((z+a*t*f-x)**2+(z+c*t*f-y)**2 -
                               (z-x)**2-(z-y)**2))
            val = np.dot(w, jac*ratio)
            if a == c:
                worst = max(worst, abs(val-1))
            else:
                expected = np.exp(lam*(x-y)*f - lam**2/(2*b)*f*f)
                require(max(abs(ratio-expected)) < 2.e-11, "opposite-shift identity")
                require(np.min(jac-np.exp(-t*t*df**2)) > -1.e-12, "Jacobian product")
                tilt = np.dot(w, np.exp(lam*(x-y)*f))
                cost = np.exp(lam**2 * (1.2**2/(2*b)+1.4**2/(4*b*b)))
                require(tilt <= cost*val+1.e-12, "midpoint kernel bound")
    require(worst < 1.e-10, "unchanged equal-sign Gram kernels")
    for n in [2, 3, 7, 19]:
        for _ in range(64):
            a = rng.normal(size=(n,n))
            a /= 2*np.linalg.norm(a, ord=2)
            s, l = np.linalg.slogdet(np.eye(n)-a@a)
            require(s>0 and .5*l >= -rm(a)**2-1.e-12, "non-normal Jacobian")
    # Adapting to the difference rather than to the midpoint is invalid.
    # For X-Y standard Gaussian in eight dimensions that choice reads
    # |X-Y| with a unit coefficient. It already violates the fixed-direction
    # unit exponential bound by Jensen's inequality.
    radial_mean = np.sqrt(2)*math.gamma(4.5)/math.gamma(4.)
    require(radial_mean > .5, "adaptive-difference negative control")
    return dict(equal_sign_error=worst, nonsymmetric_jacobians=256,
                gaussian_difference_mean=radial_mean)


def arcsine_moment(k):
    return Q(math.comb(2*k,k), 4**k)


def signal(m, p):
    """Exact Fourier integral by multinomial and beta moments."""
    # B0 = sum cos^2(k_i/2)/4. For u=sin^2(k_i/2), integrate
    # u^k(1-u)^j against the arcsine law by a rational recurrence.
    def moment(k,j):
        z = arcsine_moment(k)
        for t in range(j):
            z *= Q(2*t+1,2*k+2*t+2)
        return z
    def poly(k,normal=False):
        return [(moment(k,j)-2*moment(k+1,j) if normal else moment(k,j))
                / math.factorial(j) for j in range(p)]
    def conv(x,y):
        return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(p)]
    a = conv(poly(0,True), poly(0))
    u = conv(poly(m+1),poly(0))
    v = conv(poly(m),poly(1))
    vals = conv(a, [x+y for x,y in zip(u,v)])
    return sum(z*math.factorial(j)/4**(j+1) for j,z in enumerate(vals))


def sparse_signal(m,p):
    """Second evaluation, on the four-dimensional lifted lattice."""
    def shift(x,i,k=1):
        return tuple(a+k*(j==i) for j,a in enumerate(x))
    coeff = {(0,0,j,0):Q((-1)**j*math.comb(m,j),2**m) for j in range(m+1)}
    J = {}
    z = coeff
    for _ in range(p):
        new = {}
        for x,t in z.items():
            J[x] = J.get(x,0)+t/16
            new[x] = new.get(x,0)+t/2
            for i,k in product(range(4),[-1,1]):
                y = shift(x,i,k)
                new[y] = new.get(y,0)+t/16
        z = new
    a = Q(0)
    for x,v in coeff.items():
        y = shift(x,0)
        a += v*(4*J.get(y,0) - sum(J.get(shift(y,i,k),0)
                                   for i,k in product([2,3],[-1,1])))
    return a


def stencil():
    cases = 0
    for m,p in product((0, 1, 2, 5), (1, 2, 4, 6)):
        c = signal(m,p)
        require(c==sparse_signal(m,p),"signal methods disagree")
        require(c==0 if p==1 else c>=arcsine_moment(m)/128, "signal sign")
        cases += 1
    lower = arcsine_moment(256)/128
    vals = [signal(256,p) for p in (1,2,5,12)]
    require(vals[0]==0 < lower < vals[1] < vals[2] < vals[3], "order 256 signal")
    return dict(exact_comparisons=cases, m256=[float(x) for x in vals],
                m256_lower=float(lower))


class Grid:
    def __init__(self, n, d):
        self.n, self.d = n, d
        self.N = n**d
        edges = [(i,i+n**a) for i in range(self.N)
                 for a in range(d) if (i//(n**a))%n < n-1]
        self.x, self.y = np.array(edges).T
        self.E = len(edges)

    def diff(self, rot):
        r = rot.shape[-1]
        ar = np.arange(self.E)
        D = np.zeros((self.E, r, self.N, r))
        D[ar, :, self.x, :] = np.eye(r)
        D[ar, :, self.y, :] = -rot
        return D.reshape((r*self.E, r*self.N))

    def system(self, rot):
        D = self.diff(rot)
        H = np.linalg.inv(np.eye(D.shape[1])+self.n**2*D.T@D)
        G = self.n**2*H
        return D, G, H, G@D.T

    def gauge(self, g, links):
        return mul(mul(g[self.x], links), inv(g[self.y]))


def scalar_row(d,n):
    """Independent cosine transform, including the Neumann endpoint values."""
    j = np.arange(n)
    p = 2*np.cos(.5*np.pi*j/n)**2/n
    p[0] /= 2
    D = 4*np.sin(.5*np.pi*j/n)**2
    L = np.array([0.])
    W = np.array([1.])
    for _ in range(d):
        W = np.multiply.outer(W,p).ravel()
        L = np.add.outer(L,D).ravel()
    G = 1/(L+n**(-2))
    return np.array([np.dot(W, G), np.dot(W, L*G**2),
                     np.dot(W, G**2/n**4)])


def grid_calculus():
    """Cosine inverse, transport domination, resolvent and derivative formulas."""
    maxerr = 0.
    sample = {}
    for d, n in [(2,3), (2,5), (3,3)]:
        g = Grid(n, d)
        D0, G0, H0, J0 = g.system(np.ones((g.E,1,1)))
        spec = scalar_row(d,n)
        direct = np.array([G0[0,0], np.dot(J0[0],J0[0]), np.dot(H0[0],H0[0])])
        require(rm(spec-direct) < 1.e-11 and np.max(abs(H0.sum(1)-1))<1.e-12,
                "Neumann cosine calculation")
        for _ in range(4):
            rotations = ad(qexp(.12*rng.normal(size=(g.E,3))))
            D, G, H, J = g.system(rotations)
            blocks = G.reshape((g.N,3,g.N,3)).transpose((0,2,1,3))
            require(np.max(np.linalg.norm(blocks,ord=2,axis=(-1,-2))-G0)<1.e-11,
                    "transport majorant")
            require(rm(J@D+H-np.eye(3*g.N)) < 1.e-10, "resolvent identity")
            require(np.linalg.eigvalsh(G-J@J.T)[0] >= -1.e-11, "row square")
            speed = rng.normal(size=(g.E,3))
            h = 2.e-6
            Dp, Gp, Hp, Jp = g.system(ad(qexp(h*speed))@rotations)
            Dm, Gm, Hm, Jm = g.system(ad(qexp(-h*speed))@rotations)
            B = (Dp-Dm)/(2*h)
            da = (Jp-Jm)/(2*h)
            db = G@B.T@(np.eye(D.shape[0])-D@J)-J@B@J
            require(rm(da-db) < 3.e-7, "first variation of J")
            dc = (Hp-Hm)/(2*h)
            dd = -J@B@H-G@B.T@D@H
            require(rm(dc-dd)<1.e-7, "first variation of H")
            maxerr = max(maxerr, rm(da-db), rm(dc-dd))
            E = Dp-D
            require(rm(Hp-H+Jp@E@H+Gp@E.T@D@H)<1.e-11, "finite H identity")
            require(rm(Jp-J-Gp@E.T@(np.eye(g.E*3)-D@J)+Jp@E@J)<1.e-11,
                    "finite J identity")
    for d in [2,3]:
        out = []
        for n in ([8,32,128,512,1024] if d==2 else [4,8,16,32,64]):
            diag, row, var = scalar_row(d,n)
            out.append([n, float(diag), float(row), float(n**d*var)])
            require(1 <= var*n**d < 2 and 0 < row < diag, "row inequality at size")
        if d==2:
            require(out[-1][2]>out[0][2]*2, "2D gradient row should grow")
        else:
            require(out[-1][2]<2, "3D gradient row")
        sample[str(d)] = out
    return dict(max_derivative_error=maxerr, rows=sample)


def output(g, X, Y, noise):
    M = .5*(X+Y)+noise
    require(np.max(mag(M)) < 2 and np.min(mag(M)) > .5, "unmodified cutoff")
    q = mul(X-Y, inv(M))[:, 1:]
    D, G, H, J = g.system(ad(unit(M)))
    u = (J@q.ravel()).reshape(-1,3)
    return M,q,D,G,H,J,u


def nonlinear():
    """Exact comparisons in random frames, including the half rotation."""
    g = Grid(4,2)
    X = unit(rng.normal(size=(g.E,4)))
    epslist = np.array([.04,.02,.01,.005])
    ratio = 0.
    nohalf = 100.
    correct = 0.
    discrete = []
    maxeq = 0.
    for t in range(16):
        z0 = unit(rng.normal(size=(g.N,3)))
        defect = unit(rng.normal(size=(g.E,3)))
        noise = .2*rng.normal(size=(g.E,4))
        residual = []
        for eps in epslist:
            Y = mul(qexp(eps*defect),X)
            half = qexp(.5*eps*z0)
            z = 2*half[:,1:]
            left = inv(half)
            rawY = g.gauge(mul(half,half), Y)
            X2 = g.gauge(left, X)
            Y2 = g.gauge(left, rawY)
            require(rm(Y2 - g.gauge(inv(left),Y))<1.e-12, "half-angle gauge")
            M,q,D,G,H,J,u = output(g,X,Y,eps*noise)
            M2,q2,D2,G2,H2,J2,u2 = output(g,X2,Y2,eps*noise)
            rawM = .5*(X+rawY)+eps*noise
            A = mul(half[g.x], X) - mul(X,half[g.y])
            B = mul(half[g.x]-np.array([1.,0.,0.,0.]),X-Y) - mul(X-Y,half[g.y]-np.array([1.,0.,0.,0.]))
            e1 = mul(np.array([1.,0.,0.,0.])-inv(half[g.x]), A)
            e2 = mul(A,inv(half[g.y])-np.array([1.,0.,0.,0.])) - mul(B,inv(half[g.y]))
            require(rm(X2-X+A-e1)+rm(Y2-Y-A-e2)<1.e-12, "opposite half-rotation identities")
            require(rm(2*mul(A,inv(X))[:,1:].ravel() - g.diff(ad(X))@z.ravel())<1.e-12,
                    "real tangent coordinates")
            e = rm(M2-M)
            nohalf = min(nohalf,rm(rawM-M)/eps)
            correct = max(correct,e/eps**2)
            r = (q2-q).ravel()+D2@z.ravel()
            residual.append(rm(r))
            ratio = max(ratio, rm(r)/eps**2)
            E = D2-D
            lhs = (u2-u).ravel()
            rhs = -(np.eye(g.N*3)-H2)@z.ravel()+J2@r
            rhs += G2@E.T@(q.ravel()-D@u.ravel())-J2@E@u.ravel()
            maxeq = max(maxeq,rm(lhs-rhs))
            # The actual noise must rotate from one experiment to its gauge image.
            u3 = output(g,X,rawY,g.gauge(inv(left), eps*noise))[-1]
            require(rm(np.einsum("...ij,...j->...i",ad(left),u3)-u2)<1.e-11,
                    "noise coupling covariance")
            # Sign reversal in one common lifted edge does not change outputs.
            signs = (-1.)**rng.integers(2,size=(g.E,1))
            u4 = output(g,X*signs,Y*signs,eps*noise*signs)[-1]
            require(rm(u4-u)<1.e-11, "common center lift")
            # By contrast, a true face near -1 and one near +1 have identical
            # adjoint readings. Admissibility does not control the physical sign.
            require(rm(ad(-Y)-ad(Y)) == 0. and np.min(mag(X+Y))>1.9 and
                    np.max(mag(X-Y))<.05, "center-sign negative control")
        discrete.append(math.log(residual[0]/residual[-1])/math.log(8.))
    require(nohalf>.2 and correct<10 and ratio<30, "quadratic half-gauge cancellation")
    require(min(discrete)>1.93 and max(discrete)<2.07, "tangent remainder scaling")
    require(maxeq<1.e-11, "nonlinear resolvent comparison")
    return dict(worst_identity_error=maxeq, unaligned_over_epsilon_min=nohalf,
                aligned_over_epsilon_squared_max=correct, exponent=[min(discrete),max(discrete)])



def lifted_derivatives():
    """Test the face coefficient and the action derivative on a 4D grid.

    The normal direction is 0 and the stencil is on 23 faces. This is an
    independent directional derivative of the quaternion products on links.
    """
    L, m, p = 11, 2, 3
    shape = (L,)*4
    face = np.zeros(shape)
    for j in range(m+1):
        face[0,0,j,0] = (-1)**j*math.comb(m,j)/2**m
    f = face.copy()
    C = np.zeros_like(f)
    for _ in range(p):
        C += f/16
        f = f/2 + sum(np.roll(f,r,axis=i) for i,r in product(range(4),[-1,1]))/16
    A = np.zeros(shape+(4,))
    A[...,2] = C-np.roll(C,1,axis=3)
    A[...,3] = np.roll(C,1,axis=2)-C
    def curl(v,i,j):
        return (v[...,i,:]+np.roll(v[...,j,:],-1,axis=i)
                -v[...,j,:]-np.roll(v[...,i,:],-1,axis=j))
    def facing(V):
        x = [1,0,0,0]
        R = eye3.copy()
        z = np.zeros(3)
        def path(i,j):
            y = x.copy()
            y[i] += 1
            return mul(V[tuple(x)+(i,)], V[tuple(y)+(j,)])
        for j in range(m+1):
            a = mul(path(2,3), inv(path(3,2)))
            z += (-1)**j*math.comb(m,j)/2**m * R@(a[0]*a[1:])
            R = R@ad(V[tuple(x)+(2,)])
            x[2] += 1
        return z
    F = unit(rng.normal(size=shape+(4,)))
    raw = np.stack([mul(F, inv(np.roll(F,-1,axis=i))) for i in range(4)], axis=4)
    Z = rng.normal(size=shape+(4,3))
    first_error = 0.
    second_error = 0.
    delta = .0001
    for a in eye3:
        u = ad(F[0,0,0,0]).T@a
        axis = ad(F)@u
        V = A[...,None]*axis[...,None,:]
        first = (facing(mul(qexp(delta*V),raw))-facing(mul(qexp(-delta*V),raw)))/(2*delta)
        target = float(signal(m,p))*ad(raw[0,0,0,0,0]).T@a
        first_error = max(first_error, rm(first-target))
        dA = A[...,None]*u
        # At flat links the mixed Hessian is the pairing of two curls.
        second = sum(np.sum(curl(dA,i,j)*curl(Z,i,j)) for i in range(4) for j in range(i+1,4))
        symbol = np.sum((face-f)[...,None]*curl(Z,2,3)*u)
        require(abs(second-symbol)<2.e-14, "cochain high-frequency identity")
        # Evaluate the same mixed Hessian by differentiating full-group
        # plaquettes. Using scaled imaginary chord squares avoids loss near 1.
        def energy(s,t):
            W = mul(qexp(s*dA),qexp(t*Z))
            total = 0.
            for i,j in [(i,j) for i in range(4) for j in range(i+1,4)]:
                U = square(W,i,j)-np.array([1.,0.,0.,0.])
                total += .5*np.sum(U*U)
            return total
        diff = sum(i*j*energy(i*delta,j*delta) for i,j in product([-1,1],repeat=2))/(4*delta**2)
        second_error = max(second_error, abs(diff-symbol))
    require(first_error < 2.e-10 and second_error < 2.e-7, "link derivative mismatch")
    return dict(dual_frame_error=first_error, action_hessian_error=second_error, side=L)


def derivative_audit():
    """Check the matrix derivative in every edge coordinate, and a negative case."""
    g = Grid(3,2)
    R = ad(qexp(.24*rng.normal(size=(g.E,3))))
    D,G,H,J = g.system(R)
    I = np.eye(D.shape[0])
    column_sum = 0.
    sq = 0.
    for k,i in product(range(g.E), range(3)):
        B = np.zeros_like(D)
        B[3*k:3*k+3,3*g.y[k]:3*g.y[k]+3] = -2*cross(eye3[i])@R[k]
        dH = -J@B@H - G@B.T@D@H
        dJ = G@B.T@(I-D@J)-J@B@J
        column_sum += np.sum(dJ[0]**2)
        sq += np.sum(dH[0]**2)
    # Exact orthogonal signs replace Monte Carlo in the Hilbert--Schmidt step.
    from scipy.linalg import hadamard
    S = hadamard(2**(3*g.E-1).bit_length())[:,:3*g.E]
    sign_energy = []
    for s in S:
        B = g.diff(2*cross(s.reshape(g.E,3))@R)-g.diff(np.zeros_like(R))
        dJ = G@B.T@(I-D@J)-J@B@J
        sign_energy.append(np.sum(dJ[0]**2))
    require(abs(np.mean(sign_energy)-column_sum)<1.e-11, "sign derivative principle")
    require(sq > 1.e-3 and column_sum > 1.e-3, "weights must be differentiated")
    return dict(energy_gradient=column_sum, energy_average=sq, orthogonal_signs=len(S))


def main():
    cases = (character_and_information, sheet_and_capacity, midpoint, stencil,
             grid_calculus, nonlinear, lifted_derivatives, derivative_audit)
    answers = {f.__name__:f() for f in cases}
    print(json.dumps(answers,indent=2,sort_keys=True,default=float))


if __name__ == "__main__":
    main()
