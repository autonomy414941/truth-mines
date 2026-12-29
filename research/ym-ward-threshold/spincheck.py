#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent spin-sum and Wilson twist tests.

Python 3.10+, NumPy, SciPy, SymPy and mpmath. No data files. The rational
estimates are separate from the high-precision and grid computations.
"""

from fractions import Fraction as Q
from itertools import product
import json
from math import exp, pi, sqrt, ceil
import mpmath as mp
import numpy as np
from scipy.special import erfc, exp1
import sympy as sy


def require(p, msg):
    if not p:
        raise AssertionError(msg)


def spin_relations():
    """Each odd spatial Fock trace must have zero weight in an integer spectrum."""
    verts = [s for s in product(range(2),repeat=4) if any(s)]
    rows = []
    for i in range(4):
        for s in verts:
            if s[i] == 0:
                y = list(s)
                y[i] = 1
                rows.append([int(u == s)-int(u == tuple(y)) for u in verts])
    J = sy.Matrix(rows)
    require(J.rank() == 14 and J*sy.ones(15,1) == sy.zeros(28,1), "spin weights")
    # Exact finite enumeration of the 2^3 sign characters, including repeats.
    chi = [[1-2*((h & e).bit_count() % 2) for e in range(8)] for h in range(8)]
    require(sy.Matrix(chi)*sy.Matrix(chi).T == 8*sy.eye(8), "character table")
    for e,f in product(range(1,8),repeat=2):
        require(any(v[e]==v[f]==-1 for v in chi), "two simultaneous flips")
    # Worst sign among 8 tests in an exact example. The two middle charges
    # range over all nonzero assignments and the other two are unrestricted.
    p = [10000, 9990, 9990, 9978]
    worst = 0
    for g,e,f,k in product(range(8),range(1,8),range(1,8),range(8)):
        u = min(sum(w*v[z] for w,z in zip(p,[g,e,f,k])) for v in chi)
        require(u <= -2, "assignment escaped")
        worst = min(worst,u)
    # A pair result cannot simply be applied to three dependent charges.
    require(not any(v[1]==v[2]==v[3]==-1 for v in chi), "dependent triple")
    return dict(relations=len(rows), rank=14, sign_assignments=8*7*7*8, min_test=worst)


def constants():
    """Rational end-point bounds applying to all R>=32 and N<=exp(R/2)."""
    r = 32
    # exp(1)>8/3. The following majorants are decreasing on that range.
    inv = Q(3,8)**r
    small = 80*r*inv
    cross = 1600*r*inv
    even = 19200*r**3*inv
    periodic = Q(4,3*r)*inv  # (3r^3/4 - 20) - 5r >= r
    require(small < Q(1,20) and cross < Q(1,100), "A and A^2/B bounds")
    require(even+periodic < Q(1,100), "all omitted states")
    # Numerical inequalities used in the shell estimates, with e^pi<25
    # from pi<22/7 and an upper bound on the tail of the exponential series.
    def exp_upper(z,n):
        u = Q(1)
        p = u
        for j in range(1,n+1):
            u *= z/j
            p += u
        return p + u*z/(n+1)/(1-z/(n+2))
    require(exp_upper(Q(22,7),12) < 25, "exponential upper bound")
    v = Q(3,8)**3
    require((1+v*v)/(1-v*v)**2 <= 2 and 1/(1-v) <= Q(5,4), "odd sum")
    require(2*(v*v/(1-v*v)+6*v*v/(1-v*v)**2) <= 1, "periodic sum")
    require(((1+v)/(1-v))**3 < 2 and 4*v < (1-v)**2, "counting modes")
    require(32**3*Q(3,4)-20-5*32 >= 32, "periodic volume cost")
    return dict(max_A=float(small), max_ratio_A2_B=float(cross),
                max_tail_over_B=float(even+periodic))


def high_precision():
    """Compare a direct exponential sum with the cancellation-free formula."""
    with mp.workdps(120):
        n, R = 6, 32
        x = mp.pi*R
        def image(i,j):
            r = mp.sqrt(i*i+j*j)
            p = mp.exp(-x*r)
            # Sum +/- odd frequencies exactly by two geometric sums.
            return 2*n/mp.pi * p/r**3 * (1/(1-p*p) +
                x*r*(1+p*p)/(1-p*p)**2)
        A = mp.mpf(0)
        B = mp.mpf(0)
        direct = [mp.mpf(0)]*4
        for i,j in product(range(-5,6),repeat=2):
            if not (i or j):
                continue
            d = image(i,j)
            if i%2 and not j%2:
                A += d
            if i%2 and j%2:
                B += d
            for k,(e,f) in enumerate([(1,1),(0,1),(1,0),(0,0)]):
                direct[k] += (-1)**(e*i+f*j)*d
        weights = [mp.exp(direct[0]-z) for z in direct]
        imbalance = weights[1]+weights[2]-weights[0]-weights[3]
        stable = 2*mp.exp(-2*A)*(mp.expm1(2*B)-2*mp.sinh(A)**2)
        leading = 2*mp.sqrt(2)*n/mp.pi*(1+mp.sqrt(2)*x)*mp.exp(-mp.sqrt(2)*x)
        require(abs(imbalance/stable-1) < mp.mpf("1e-52"), "cancellation-free identity")
        require(abs(B/leading-1) < mp.mpf("1e-63"), "leading diagonal winding term")
        require(stable > 3*B and 0 < A**2 < B/100, "tiny positive imbalance")
        require(sum(map(float,weights[1:3]))-float(weights[0])-float(weights[3]) == 0,
                "binary64 cannot resolve this example")
        return dict(N=n, R=R, A=mp.nstr(A,22), B=mp.nstr(B,22),
                    imbalance=mp.nstr(imbalance,22), binary64=0)


def integer_grid(d,m):
    return np.indices((2*m+1,)*d).reshape(d,-1).T-m


def ewald(frame,spins,m=6):
    """Poisson-resummed heat integral split at pi for dimensions three and four."""
    dim = len(frame)
    if dim==4 and not any(spins):
        return -np.inf  # log determinant of a zero-mode problem
    vol = np.linalg.det(frame)
    idx = integer_grid(dim,m)
    nz = idx[np.any(idx,axis=1)]
    h = np.sum((nz@frame.T)**2,axis=1)
    signs = 1-2*((nz@np.array(spins))%2)
    large = np.sum(signs*(1+pi*h)*np.exp(-pi*h)/h**2)
    a = pi*pi*np.sum(((idx+np.array(spins)/2)@np.linalg.inv(frame))**2,axis=1)
    if dim==3:
        vals = 2*sqrt(pi)*np.exp(-a/pi)-2*np.sqrt(pi*a)*erfc(np.sqrt(a/pi))
    else:
        vals = exp1(a/pi)
    return float(-pi*pi/2+large+pi**(dim/2)*np.sum(vals)/vol)


def vacuum(frame,s):
    m = max(6,ceil(5*np.linalg.norm(frame,ord=2)))
    return 2*np.linalg.det(frame)/pi**2*ewald(frame,s,m)


def fock(frame,s,tau,t,shift):
    """Independent Fourier occupation product for one complex Dirac field."""
    if not (any(s) or tau):
        return -np.inf
    modes = 2*pi*((integer_grid(3,12)+np.array(s)/2)@np.linalg.inv(frame))
    z = np.exp(-t*np.linalg.norm(modes,axis=1)+1j*(modes@shift))
    return -t*vacuum(frame,s)+4*float(np.sum(np.log1p(-(-1)**tau*z).real))


def determinant_check():
    """Spin by spin, including skew periods and rotations of the time axis."""
    maxerr = 0.
    cases = 0
    matrices = [np.eye(4),
                np.array([[1.,0.,0.,0.5],[0.,1.125,0.,0.],[0.,0.,0.9375,0.],[0.,0.,0.,1.25]]),
                np.array([[1.1,0.25,-0.2,0.4],[0.,1.,0.125,-0.4],
                          [0.,0.,0.9,0.3],[0.,0.,0.,1.125]])]
    # Independently reconstruct each determinant as a heat trace in every
    # direction. A QR decomposition produces the real spectator shear.
    for frame in matrices:
        for s in product(range(2),repeat=4):
            if not any(s):
                continue
            D = -2*np.linalg.det(frame)/pi**2*ewald(frame,s)
            for j in range(4):
                order = [k for k in range(4) if k!=j]+[j]
                Qm, Rm = np.linalg.qr(frame[:,order])
                Rm = np.sign(np.diag(Rm))[:,None]*Rm
                A = fock(Rm[:3,:3], [s[k] for k in order[:3]],s[j],Rm[3,3],Rm[:3,3])
                maxerr = max(maxerr,abs(A-D))
                cases += 1
    require(maxerr < 1e-10, "spin-resolved comparison failed")
    return dict(log_determinants=cases, max_abs_error=float(maxerr))


def oblique():
    frame = np.array([[1,1,1],[-1,0,1],[0,-1,1]],dtype=float)
    require(np.linalg.det(frame) > 0, "orientation")
    gram = frame.T@frame
    U = np.array([[0,-1,0],[1,1,0],[0,0,1]])
    require(np.array_equal(U.T@gram@U,gram), "order-six symmetry")
    spins = list(product(range(2),repeat=3))
    energies = {s: float(vacuum(frame,s)) for s in spins}
    best = min(energies.values())
    ground = [s for s in spins if abs(energies[s]-best)<1e-10]
    require(ground==[(0,1,1),(1,0,1),(1,1,1)], "triangular ground")
    for s in ground:
        require(tuple((U.T@np.array(s))%2) in ground, "spin permutation")
    cube = {s: vacuum(np.eye(3),s) for s in spins}
    require(min(cube,key=cube.get) == (1,1,1), "cubic ground")
    return dict(ground=["".join(map(str,s)) for s in ground],
                gap_to_other_vacua=min(e-best for e in energies.values() if e-best>1e-10))


def two_derivative_check():
    """Dirac stress with endpoint derivatives, over exact rationals.
    Remove pi^-4. Use the four-gamma trace before differentiating.
    """
    inds = range(4)
    e = sy.eye(4)
    tangent = e[:,3]
    def spinor(s,i,j):
        # S(u)=(gamma.u)/(2 |u|^4) with the pi^-2 removed.
        v = s*tangent
        g = v/2
        gi = (e[:,i]-4*v*v[i])/2
        gj = (e[:,j]-4*v*v[j])/2
        gij = -2*(e[:,i]*v[j]+e[:,j]*v[i]+v*e[i,j])+12*v*v[i]*v[j]
        return g,gi,gj,gij
    cache = {(s,i,j):spinor(s,i,j) for s in (1,-1) for i,j in product(inds,repeat=2)}
    def term(a,i,b,j):
        L,Li,Lj,Lij = cache[1,i,j]
        M,Mi,Mj,Mij = cache[-1,i,j]
        def tr(x,y):
            return 4*(x[a]*y[b]+x[b]*y[a]-e[a,b]*x.dot(y))
        return -(tr(Lij,M)+tr(Li,Mj)+tr(Lj,Mi)+tr(L,Mij))/16
    T = sy.diag(1,1,1,-1)
    total = sy.Integer(0)
    for a,i,b,j in product(inds,repeat=4):
        c = term(a,i,b,j)+term(i,a,b,j)+term(a,i,j,b)+term(i,a,j,b)
        target = T[a,b]*T[i,j]+T[a,j]*T[i,b]-e[a,i]*e[b,j]/2
        require(c==target, "spinor pair derivative")
        if (a,i)==(b,j):
            total += T[a,a]*T[i,i]*c
    require(total==18, "stress normalization")
    return dict(tensor_entries=256, reflected_sum=int(total), dirac_per_maxwell=2)


def slab_test():
    """Check the exponentially small x splitting against independent heat sums."""
    # R small enough here that direct Ewald subtraction is still useful.
    out = []
    for R in [1.,1.5,2.,3.]:
        frame = np.diag([R,1.,1.])
        direct = float(vacuum(frame,(0,1,1))-vacuum(frame,(1,1,1)))
        p = integer_grid(2,12)+0.5
        w = 2*pi*np.linalg.norm(p,axis=1)
        from scipy.special import k1
        ans = 8/pi * sum(np.dot(w,k1(w*d*R))/d for d in range(1,41,2))
        require(abs(direct/ans-1)<2e-8, "Bessel splitting")
        if R == 3.:
            short = 2*R/pi**2*(ewald(frame,(0,1,1),6)-ewald(frame,(1,1,1),6))
            require(abs(short/ans-1) > 0.001, "fixed reciprocal grid should fail")
        mu = sqrt(2)*pi
        lead = 32/pi*sqrt(pi*mu/(2*R))*exp(-mu*R)
        out.append(dict(R=R,splitting=direct,ratio_to_leading=direct/lead))
    # In the square transverse box compare to the exact inverse length scaling.
    for s in [1,3,8,64]:
        require(abs(2*sqrt(2*(pi/s)**2)*s-2*sqrt(2)*pi)<1e-12, "rescaling")
    return out


def main():
    checks = [spin_relations,constants,high_precision,determinant_check,
              oblique,two_derivative_check,slab_test]
    print(json.dumps({f.__name__: f() for f in checks},indent=2,sort_keys=True))


if __name__=="__main__":
    main()
