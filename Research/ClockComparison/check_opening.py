"""Verify the two shift identities and the light-cone scales in opening.tex."""
from math import cos, sin, sqrt, pi
from random import Random
import sympy as sp


def identities():
    # Use polynomial sections of first angular jets, without any field equation.
    s, t = sp.symbols("s t")
    gen = Random(782926)

    def poly():
        return sum(gen.randrange(-4, 5)*s**i for i in range(3))

    def integ(f):
        return f.applyfunc(integ) if isinstance(f, sp.MatrixBase) else sp.integrate(f, (s, -1, t))

    for _ in range(6):
        def vm():
            return sp.Matrix([poly(), poly()])
        B, da = vm(), vm()
        b0 = B.subs(s, -1)
        D = B-b0
        P = sp.eye(2)+sp.Matrix([[poly(), poly()], [0, poly()]])
        g = sp.eye(2)+P.T*P
        chi = g.diff(s)/2
        axi = (da-g*B.diff(s))/2
        au = poly()
        left = integ(da)
        right = (g*D).subs(s, t)+2*integ(axi-chi*D)
        assert (right-left).applyfunc(sp.expand) == sp.zeros(2, 1)
        left = integ(au+b0.dot(da))
        right = (integ(au+B.dot(da)+D.dot(chi*D)-2*axi.dot(D))
                 - D.dot(g*D).subs(s, t)/2)
        assert sp.expand(right-left) == 0
    print("Six polynomial pairs with moving metrics and arbitrary transverse derivatives passed")


def flat_band():
    # Minkowski g=-2 du dz+dx^2, z=F+u|b|^2/2, x=y+u b, b=F_y
    # F=v+amp*lam^2*sin(v/lam^2)*sin(y/lam). Only first angle moves.
    # Work in phase coordinates. Reduce the initial v-phase modulo 2*pi
    # by placing the pulse at v=-2h. Take u=0 at the first corner.
    worst_elong = 0.
    for n in [2, 4, 6, 8]:
        lam = 10.**(-n)
        amp = lam**.2/8
        h = lam**1.2
        l = lam**.3
        worst = 0.
        for d in [h, lam**2, lam**3, lam**4]:
            worst_elong = max(worst_elong, l/d)
            V = d/lam**2
            for p in [.123, 1.4, 2.8]:
                a0 = 1+amp*sin(p)
                r = sqrt(2*a0*l*d)

                def cone(rad, c):
                    # x=lam*p+rad*c, solve the final transport for y.
                    # z(v+d)-z(v) is evaluated without subtracting large coordinates.
                    w = rad*c/lam
                    for _ in range(8):
                        w -= ((w+l*amp*sin(V)*cos(p+w)-rad*c/lam)
                              /(1-l*amp*sin(V)*sin(p+w)))
                    b = amp*lam*sin(V)*cos(p+w)
                    dz = d+amp*lam**2*sin(V)*sin(p+w)+l*b*b/2
                    return 2*l*dz-rad**2
                for k in range(18):
                    c = cos(2*pi*k/18)
                    lo, hi = 0., 2*r
                    assert cone(lo, c)>0 and cone(hi, c)<0
                    for _ in range(50):
                        mid = (lo+hi)/2
                        if cone(mid, c)>0:
                            lo = mid
                        else:
                            hi = mid
                    worst = max(worst, abs(hi/r-1))
        assert worst < 2*amp
        print(f"lambda={lam:.0e}, shift derivative scale={amp/lam:.5g}, "
              f"largest measured fractional aperture error={worst:.5g}")
    assert worst_elong > 1.e28
    print(f"maximum longitudinal/transverse ratio={worst_elong:.4g}")


if __name__ == "__main__":
    identities()
    flat_band()
