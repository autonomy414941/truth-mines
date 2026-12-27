"""Counterchecks for the optical argument. Run with Python and SymPy.

The first check takes place on the rotation axis of exact subextremal
Kerr. It does not assert off-axis maximality or model a generic spacetime.
The remaining tests are models for possible errors in inference.
"""
import sympy as sp


def kerr_axis():
    # g = -F du^2 - 2 du dr on the axis, u retarded, v = u + 2 r*.
    # Use M = 5 and a = 4, so r_- = 2 and r_+ = 8.
    r, R = sp.symbols("r R", positive=True)
    q = sp.symbols("q", positive=True)  # q = 1 - t

    def F(x):
        return (x - 2) * (x - 8) / (x**2 + 16)

    def tortoise(x, sign):
        return x + sp.Rational(40, 3)*sp.log(sign * (x-8)) - sp.Rational(10, 3)*sp.log(x-2)

    for sign in (-1, 1):
        assert sp.simplify(sp.diff(tortoise(r, sign), r) - 1/F(r)) == 0
    g = sp.Matrix([[-F(r), -1], [-1, 0]])
    dv = sp.Matrix([1, 2/F(r)])
    k = -g.inv() * dv
    assert (k.T * g * k)[0].simplify() == 0
    assert g.det() == -1 and g.subs(r, 2).det() == -1
    # The radial null congruence is an affine null gradient. The observer
    # u = q, r = r_- + q is timelike up to and including the smooth face.
    U = sp.Matrix([-1, -1])
    norm = (U.T * g * U)[0].subs(r, 2+q)
    assert sp.simplify(norm.subs(q, 0)) == -2
    assert all(c < 0 for c in sp.Poly(sp.together(norm).as_numer_denom()[0], q).all_coeffs())
    frequency = -(U.T * g * k)[0].subs(r, 2+q)
    v = q + 2*tortoise(2+q, -1)
    assert sp.simplify(frequency + sp.diff(v, q)) == 0
    assert sp.limit(q * frequency, q, 0, dir="+") == sp.Rational(20, 3)
    assert sp.limit(v/sp.log(1/q), q, 0, dir="+") == sp.Rational(20, 3)
    # On t_BL=0 at R>8, v=r*(R). Then dR/dt=F(R) dv/dt.
    # P(R d_R) is the spatial momentum on that slice.
    P = -R/F(R)
    dlog_R_sq = 2*F(R)*frequency/R
    assert sp.simplify((-P) * dlog_R_sq - 2*frequency) == 0
    assert sp.limit(tortoise(R, 1)/R, R, sp.oo) == 1
    assert sp.limit(F(R), R, sp.oo) == 1
    print("Kerr axis: first variation exact, q*frequency -> 20/3, metric smooth.")


def amplitude():
    # R = -log(1-t). Normalized ray gain dt is dR/R, with infinite
    # mass. A smooth field a = exp(-R) still has finite derivative energy.
    t = sp.symbols("t", positive=True)
    R = -sp.log(1-t)
    assert sp.diff(sp.log(R), t) == sp.diff(R, t)/R
    assert sp.limit(sp.log(R), t, 1, dir="-") == sp.oo
    assert sp.diff(sp.exp(-R), t)**2 == 1
    # More strongly, for any positive integer p one can have dR/dt=R^a
    # on a finite interval with d(R^-p)/dt square integrable. Use a=2.
    for p in range(1, 10):
        assert sp.integrate(sp.diff((1-t)**p, t)**2, (t, 0, 1)) == sp.Rational(p*p, 2*p-1)
    print("Amplitude: divergent normalized gain coexists with finite derivative energy.")


def singular_clock():
    # On the triadic approximants the Cantor function carries mass one
    # on intervals with total length vanishing. The limiting left slope
    # at the right endpoint is unbounded. The a.e. derivative alone
    # cannot measure a monotone function's entire variation.
    for n in range(1, 42):
        assert (2**n) * sp.Rational(1, 3**n) * sp.Rational(3, 2)**n == 1
    assert (3/2)**41 > 10**7 and (2/3)**41 < 10**-7
    print("Cantor check: mass = 1, support length < 1e-7 at depth 41.")


def category():
    # Enumerate rational points in a unit interval. For each n>=1, the
    # open union U_n of radius 2^(-n-j-3) balls about center j>=1
    # contains every rational but has measure at most 2^(-n-2).
    j = sp.symbols("j", integer=True, positive=True)
    for n in (1, 2, 8, 32):
        assert sp.summation(2 * sp.Rational(1, 2)**(n+j+3), (j, 1, sp.oo)) == sp.Rational(1, 2**(n+2))
    # Decreasing superlevel sets with divergent vertical gain on the
    # residual intersection, yet finite total mass across labels.
    assert sp.summation(sp.Rational(1, 2)**(j+2), (j, 1, sp.oo)) == sp.Rational(1, 4)
    print("Category check: a dense G-delta may be null, total mass <= 1/4.")


if __name__ == "__main__":
    kerr_axis()
    amplitude()
    singular_clock()
    category()
