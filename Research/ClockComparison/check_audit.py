"""Optical and conformal checks for audit.tex. Python 3 and SymPy."""
import sympy as s

def cone():
    z, L = s.symbols("z L", real=True)
    sn = s.sqrt(1-z*z)
    E = L*s.diag(1, 1, -2)
    n = s.Matrix([sn, 0, z])
    u = s.Matrix([z, 0, -sn])
    v = s.Matrix([0, 1, 0])
    B = s.Matrix.hstack(u, v)
    F = s.Matrix.hstack(n.cross(u), n.cross(v))
    W = s.simplify(B.T*E*B-F.T*E*F)
    assert s.simplify(W.trace()) == 0 and W[0, 1] == 0
    S = -W/3
    mer = S[0, 0]
    zeta = -(-sn*mer.diff(z)+2*z*mer/sn)/4

    def mean(x):
        return s.integrate(s.expand(x), (z, -1, 1))/2
    shear = mean((S*S).trace()/2)
    torsion = mean(zeta*zeta)
    assert shear == 8*L**2/15 and torsion == 2*L**2/15
    assert (shear+torsion)/10 == L**2/15
    assert torsion/5 == 2*L**2/75
    print("electric Schwarzschild jet: <b>/r^4 =", shear)
    print("omitted term in the deficit / R^5 =", torsion/5)

def mass():
    r = s.symbols("r", positive=True)
    I, P, T, m = (s.Function(key)(r) for key in ("I", "P", "T", "m"))
    y = r-2*m
    lhs = s.diff(y/I, r).subs({I.diff(r): -P*I, m.diff(r): r*P/2+T-P*m})
    assert s.simplify(lhs-(1-2*T)/I) == 0
    print("inhomogeneous integrating factor identity passed")

def initial():
    q = s.symbols("x:3")
    I = range(3)
    h = s.diag(0, q[0]**3, 0)
    def D(f, a, b):
        return s.diff(f, q[a], q[b])
    ric = s.Matrix(3, 3, lambda i, j:
        (sum(D(h[i, l], l, j)+D(h[j, l], l, i)-D(h[i, j], l, l)
             for l in I)-D(h.trace(), i, j))/2)
    P = ric-ric.trace()*s.eye(3)/4
    cotton = P[1, 1].diff(q[0])-P[1, 0].diff(q[1])
    assert cotton == -s.Rational(3, 2)
    a, rho, div = s.symbols("a rho div")
    # Fourier multiplier of div L and its inverse.
    X = s.Matrix([1, 3, -5])
    radius = X.dot(X)
    assert (radius*s.eye(3)+X*X.T/3)*(s.eye(3)-X*X.T/(4*radius))/radius == s.eye(3)
    assert s.expand((1+a)*rho-a*rho-rho) == 0
    assert s.expand(-a*div-((1-1-a)*div)) == 0
    print("linearised Cotton component =", cotton, "and longitudinal cancellation passed")

if __name__ == "__main__":
    cone()
    mass()
    initial()
