"""Boundary extension of AxialCheck.py to h'' ~ Y/(1-s).
Uses exact rational polynomial identities. Run with Python and SymPy.
The interpretation as the cubic curvature coefficient is in CubicScattering.md.
"""
import sympy as sy
from AxialCheck import s, z, p, q, probes, axial, ricci_coefficients, angular_ibp, check


def verify():
    edge = {}
    for name, odd, probe in probes():
        L = ricci_coefficients(probe, [(0, 0), (0, 1)])[0, 1]
        bulk, end = axial(L)
        a, b = map(angular_ibp, (bulk, end))
        check(a[0]-sy.diff(a[1], s)+sy.diff(a[2], s, 2))
        for c in (a[1]-sy.diff(a[2], s)+b[0], a[2]+b[1], b[2]):
            for t in (-1, 1):
                check(c.subs(s, t))
        edge[name] = sy.factor(sy.cancel(b[2]/(1-s)).subs(s, 1))
        expected = -q(5, 16)*p**2 if name == "23" else sy.S.Zero
        check(edge[name]-expected)
        print(name, "lim b2/(1-s) =", edge[name])
    norm = sy.integrate(p**2, (z, -1, 1))
    moment = sy.cancel((-q(16, 33))/(-q(5, 16)))
    projected = sy.cancel(moment/norm)
    cubic = sy.cancel(projected/q(2, 3))
    check(moment-q(256, 165))
    check(projected-q(16, 11))
    check(cubic-q(24, 11))
    print("moment", moment, "norm integral", norm)
    print("axial projection", projected, "equivariant cubic coefficient", cubic)


if __name__ == "__main__":
    verify()
