"""Flat-spacetime checks of the change of slice and near-infinity scale arithmetic.

Requires only Python's standard library. No PDE or nonlinear stability result is
encoded here. Failure and comparison cases are deliberately included.
"""
from fractions import Fraction as F
from math import sqrt, isclose


def require(cond, reason):
    if not cond:
        raise AssertionError(reason)


def flat_planes():
    count = 0
    for v in (F(0), F(1, 12), F(-1, 8), F(3, 4)):
        for cos in (F(i, 12) for i in range(-12, 13)):
            q = v*cos
            for b in (F(2), F(17), F(100)):
                for d in (F(0), b/3, -b/2):
                    for R in (10*b, 30*b, 1000*b):
                        # On the old plane t=0, the two null fronts have
                        # radii r=b+t and r=R-t. Intersect t=d+v*x1.
                        ro = (b+d)/(1-q)
                        ri = (R-d)/(1+q)
                        to = d+q*ro
                        ti = d+q*ri
                        require(ro-to == b and ri+ti == R, 'same fronts')
                        t = (R-b)/2
                        require(t > to and t > ti and 0 < ro < ri, 'nested and future cuts')
                        require(R-t == b+t == (R+b)/2, 'old crossing and remaining length')
                        # Energy of (1,-n) relative to the graph normal for
                        # the inward ray. The new affine parameter is E times t.
                        E2 = (1+q)**2/(1-v*v)
                        require(E2 >= (1-abs(v))/(1+abs(v)), 'normalization lower bound')
                        require(E2 <= (1+abs(v))/(1-abs(v)), 'normalization upper bound')
                        post2 = E2*(R-t)**2
                        require(post2 >= (R+b)**2/28, 'fixed slope lower bound')
                        count += 1
    # Check the need for the boost bound, by letting the plane become null.
    n = 10**4
    v = F(n**4-1, n**4+1)
    require((1-v)**2/(1-v**2) == F(1,n**4), 'near-null energy loss')
    require(F((n+1)**2,4)*(1-v)**2/(1-v**2) < F(1,n**2),
            'unguarded rescaling of growing tests')
    print('PASS ', count, 'exact planar cut pairs and degeneration toward a null slice')


def tilted_graphs():
    # f(x) = d + v*x1/(1+r^2)^(3/8) has unbounded height with scaled
    # first derivatives decaying as r^(-3/4). Solve for both rim radii.
    count = 0
    for v in (-0.008, 0.008):
        for d in (-0.002, 0, 0.002):
            for i in range(-50,51):
                mu = i/50
                def f(r):
                    return d+v*mu*r/(1+r*r)**0.375
                def rim(R, sign):
                    lo, hi = 0.9*R, 1.1*R
                    for _ in range(64):
                        r = (lo+hi)/2
                        if r-sign*f(r) > R:
                            hi = r
                        else:
                            lo = r
                    r = (lo+hi)/2
                    require(isclose(r-sign*f(r), R, rel_tol=2e-15), 'intersection')
                    b = -0.75*v*mu*r*r/(1+r*r)**1.375
                    a = v/(1+r*r)**0.375
                    E = (1-sign*(mu*a+b))/sqrt(1-a*a-b*b-2*a*b*mu)
                    require(abs(E-1) < 0.03/R**0.75, 'graph normalization')
                    return r, E
                b = 10
                r0, _ = rim(b,+1)
                for R in (40, 100, 10000, 10**8, 10**12):
                    r1, E = rim(R,-1)
                    require(r1 > r0 and (R-b)/2 > max(f(r0), f(r1)), 'graph nesting')
                    require(E*(R+b)/2 > R/3, 'inward length')
                    for A, sign in ((b,1), (R,-1)):
                        eta = 0.02
                        # Solve r=A+sign*eta*sqrt(1+r^2) on the upper slice.
                        r = (A+sign*eta*sqrt(A*A+1-eta*eta))/(1-eta*eta)
                        require(isclose(r-sign*eta*sqrt(1+r*r), A, rel_tol=2e-15),
                                'common upper trace')
                    count += 1
    print('PASS ', count, 'sign-changing sublinear graph cut pairs, upper traces and energies')


def scaling():
    for n in range(2, 55):
        start = 128**n
        for j in (0, n//2, n-1):
            ratio = 128**j
            # At scale L1 the squared cost for sigma=3/4 is sqrt(ratio)/(N*L1).
            squared_again = F(ratio, (n*start)**2)
            require(squared_again <= F(1, n*n*start), 'rescaled half-weight bridge')
            require(F(start*ratio, n*start*ratio) == F(1,n), 'physical half-weight bridge')
    require(2*F(3,4) > 1, 'integrable maximal initial energy')
    require(2*F(1,2) == 1, 'half-weight fails that integrability test')
    print('PASS  rescaled and unscaled shell costs, and threshold in the initial integral')


if __name__ == '__main__':
    flat_planes()
    tilted_graphs()
    scaling()
