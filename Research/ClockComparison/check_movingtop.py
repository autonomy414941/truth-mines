"""Checks of the graph flux, the clock substitution, and the two caps."""
from fractions import Fraction as Q
from random import Random
import numpy as np

rng = Random(49843277)


def num():
    return Q(rng.randint(-8, 8), rng.randint(1, 7))


def vec():
    return np.array([num(), num()], dtype=object)


def sym():
    a, b, c = num(), num(), num()
    return np.array([[a, b], [b, c]], dtype=object)


def verify():
    # Work in geodesic coordinates of the original angular cut at a hit.
    a, k, mu = [abs(num())+1 for _ in range(3)]
    z, xi, nu = vec(), vec(), vec()
    H, K, T = sym(), sym(), sym()
    tl = vec()  # Hessian(L,F'_i)
    h = (k*k*(z@z)+mu)/(2*k)
    theta = H.trace()
    dz = -z/a
    da = a*(xi+nu)
    mdot = a*(theta*np.identity(2, dtype=object)-2*H)
    # Original component derivatives, then differentiate the evaluated density.
    DZ = K + (h/k)*H - np.outer(H@z-xi, z) + (T+np.outer(z, tl))/k
    LZ = H@z + nu + tl/k
    div_graph = DZ.trace()+dz@(mdot@z+a*LZ)
    target = K.trace()+(h/k-z@z)*theta+(xi-nu)@z+T.trace()/k
    assert div_graph == target
    # Compute the top boundary of B using the fixed-level Hessian of F.
    DfixedP = DZ + np.outer(dz, a*LZ-da)
    assert DfixedP[0, 1] == DfixedP[1, 0]
    top = K.trace()-DfixedP.trace()+theta*(z@z)/2
    flux = -2*a*(xi-H@z)
    result = top + dz@flux
    assert result == -mu*theta/(2*k*k)-T.trace()/k
    raw_cap = K.trace()-theta*(z@z)/2 + (xi-nu)@z
    assert raw_cap-div_graph == result
    # Multiplication by F in the bottom density.
    p, dtheta = vec(), vec()
    dp = sym()
    curvature_minus_div = num()
    f = -abs(num())
    divtheta = theta*dp.trace()+dtheta@p
    bottom = K.trace()-dp.trace() + theta*(p@p)/2 + f*(curvature_minus_div+divtheta)
    lower = K.trace()-theta*(p@p)/2 + f*curvature_minus_div
    divfactor = (1-f*theta)*dp.trace()-(theta*p+f*dtheta)@p
    assert lower-divfactor == bottom
    return abs(result)


def caps():
    # A flat optical clock, t = v + (1+m^2)u/2 + m x.
    # At tau=u=0, clamp z=-m x to [bottom,upper] on [-1,1].
    # Weak boundary -div(Z) is negative at the upper interface.
    m = Q(3, 2)
    for n in (1, 2, 5, 10, 30):
        bottom, upper = -Q(1), -Q(1, 2**n)
        left, right = -upper/m, -bottom/m
        # Test with eta(x)=(1-x^2)^2, integral of m eta' on [left,right].
        def eta(x):
            return (1-x*x)**2
        direct = m*(-2*(right**2-left**2)+right**4-left**4)
        top_flux = -m*eta(left)
        bottom_flux = m*eta(right)
        assert direct == top_flux+bottom_flux
        assert top_flux < 0 < bottom_flux


def absorption():
    # Across each interval of length dt, integrate theta^2 exactly.
    for _ in range(96):
        theta0, ts = num(), Q(1, 2**12)
        theta, l1, l2, energy = theta0, Q(0), Q(0), Q(0)
        v = vec()
        for _ in range(65):
            shear = sym()
            H = shear-(shear.trace()-theta)*np.identity(2, dtype=object)/2
            # Instantaneous two-plane inequality.
            assert (v@v)*(H@H).trace() <= 4*(v@H@H@v)+2*theta**2*(v@v)
            f = abs(num())
            t1 = theta-f*ts
            energy += f*ts
            l1 += ts*(abs(theta)+abs(t1))/2
            l2 += ts*(theta**2+theta*t1+t1**2)/3
            theta = t1
        assert l2 <= l1*(abs(theta0)+energy)


if __name__ == "__main__":
    costs = [verify() for _ in range(360)]
    print("360 rational graph jet checks, largest magnitude", float(max(costs)))
    caps()
    absorption()
    print("Upper and lower cap signs, focusing and two-plane inequalities passed")
