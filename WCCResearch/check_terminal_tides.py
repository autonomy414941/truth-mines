"""Local checks for the two terminal-ray notes. No nonlinear claim is tested."""
from fractions import Fraction as F
import math
import random
import sympy as sy


def require(check, label):
    if not check:
        raise AssertionError(label)


def eq(a, b, label):
    diff = sy.cancel(a-b)
    if diff != 0:
        raise AssertionError((label, diff))


def algebra():
    w, m, u, v, k, du, xi, a, h = sy.symbols("w m u v k du xi a h", real=True)
    q = sy.Rational(1, 4)
    d = (k-1)*(m*m+u*u)+(m+u)**2+k*(v-w/k)**2
    dm = q-m*m-u*u-v*v
    eq(-du+2*w*v-2*m*u, k*q+w*w/k-k*dm-du-d, "rotation")
    eq(k*d-(k*m+u)**2, (k*k-1)*u*u+k*k*(v-w/k)**2, "defect")
    # The same matrix multiplier obtained by rotating a point Jacobi tensor.
    J = sy.Matrix([[0, -1], [1, 0]])
    H = sy.diag(1, -1)
    I = sy.eye(2)
    for rate, D, Dp, ampl in [
        (w, sy.Matrix([[0, w], [w, h]]),
         sy.diag(0, 2*q-2*w*w-h*h), q+w*w),
        (w, sy.Matrix([[0, 2*q], [2*q, 0]]), sy.zeros(2), w),
    ]:
        check = Dp+rate*(J*D-D*J)+D*D-q*I+ampl*H
        for t in check:
            eq(t, 0, "critical Riccati")
    symbol = (xi*xi+q+w*w)*I-a*H-2*sy.I*w*xi*J
    eq(symbol.det(), (xi*xi+q-w*w)**2+w*w-a*a, "frequency determinant")
    a0 = q+w*w
    eq(du*du+2*a0*v*v-4*w*du*v,
       4*(q-w*w)/(4*a0)*du*du+2*a0*(v-w*du/a0)**2, "low square")
    eq((du*du+2*a0*v*v-4*w*du*v).subs(w, 2*q),
       (du-v)**2, "transition")
    L, M, b, bp, h0, wi, vi = sy.symbols("L M b bp h0 wi vi")
    beta = (w*w-q)/w
    eq(1/(w+2*q)+1/(w-2*q), 2/beta, "mean kinetic inverse")
    eq(((w+2*q)-(w-2*q))/2, 2*q, "mean potential")
    # Terms through order s^-2 when differentiating the periodic primitives.
    eq(-bp+b*b*(wi-1/beta)+h0*(vi-2*q)-b*b*wi-h0*vi,
       -bp-b*b/beta-h0/2, "two primitive signs")
    eq((xi**2+q)*(xi**2+9*q), xi**4+10*q*xi**2+9*q*q,
       "Rellich and log constant")
    # Check the scalar ground-state identity with independent formal logs.
    # z_i = 1/(s L_1 ... L_i), z_i'=-z_i sum_{j<=i} z_j.
    z = sy.symbols("z:13")
    for n in range(13):
        r = sum(z[:n+1])/2
        rp = -sum(z[i]*sum(z[:i+1]) for i in range(n+1))/2
        eq(-rp-r*r, q*sum(t*t for t in z[:n+1]), "Hardy series")
    print("PASS  rotation, screen equations, symbol, critical constants and 13 Hardy orders")


def rates():
    rng = random.Random(4711)
    n = 0
    for w in ([F(0), F(1, 2), F(1000)] +
              [F(1, 2)+F(t, 10**r) for t in (-1, 1) for r in range(1, 32)] +
              [F(rng.randint(0, 1000), rng.randint(1, 1000)) for _ in range(500)]):
        z = max(0, w*w-F(1, 4))
        lam = F(1, 4)+w*w if not z else w
        k = max(1, 2*w)
        require(k*F(1, 4)+w*w/k == lam, "two envelope calculations")
        for factor in [F(0), 1-F(1, 10**30), 1, 1+F(1, 10**30), 2]:
            a = lam*factor
            det = (z+F(1, 4)+w*w)**2-a*a-4*w*w*z
            require((det < 0) == (factor > 1), "negative mode")
            require((det == 0) == (factor == 1), "double zero")
            n += 1
        if w > F(1, 2):
            # The frequency Hessian and the amplitude derivative of the
            # lower band independently give the high-rate Hardy coefficient.
            kinetic = 1-F(1, 4)/w**2
            slope = 1/(2*w)
            require(kinetic/(4*slope) == z/(2*w), "high coefficient")
            require(w/2 > z/(2*w), "negative control, arithmetic kinetic")
        if 0 < w < F(1, 2):
            require(lam > w, "negative control, no real carrier at xi^2 < 0")
    print("PASS ", n, "exact amplitude/rate conditions, including both sides of 1/2")


def footprint():
    rng = random.Random(344)
    n = 0
    # Two nearby contact directions supported by balls disjoint from both
    # footprint points. Keep only pairs satisfying both exterior inequalities.
    for _ in range(50000):
        theta, phi = [rng.uniform(-math.pi, math.pi) for _ in range(2)]
        a = complex(math.cos(theta), math.sin(theta))
        b = complex(math.cos(phi), math.sin(phi))
        y = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
        if abs(y-a) < 1 or abs(y+b) < 1:
            continue
        s, t = [rng.uniform(0.25, 0.5) for _ in range(2)]
        p, q = a*s, y+b*t
        require(((p-q)*(-y).conjugate()).real+1e-12 >= (1-(s+t)/2)*abs(y)**2,
                "tangent ball monotonicity")
        require(abs(y) <= 2*abs(p-q)+1e-12 and abs(s-t) <= abs(p-q)+1e-12,
                "unique foot estimate")
        require(abs(a-b) <= 16*abs(p-q)+1e-12, "direction estimate")
        n += 1
    print("PASS ", n, "numerical pairs of supported feet in a plane")


def jacobi():
    # Exact trace-free inverse-square example A'' + diag(1,-1)/(4r^2) A=0
    # in the finite-end convention r=1-t. At criticality the first component
    # of a supporting J is sqrt(r), while the point field is sqrt(r) s.
    c = 1/math.sqrt(2)
    for i in range(1, 161):
        s = i/4
        for alpha in (0, c, -c):
            j = math.exp(alpha*s)
            D = -math.expm1(-2*alpha*s)/(2*alpha) if alpha else s
            y = math.sinh(alpha*s)/alpha if alpha else s
            require(math.isclose(j*D, y, rel_tol=2e-14), "Jacobi reduction")
            require(math.isclose(1/y**2, math.exp(-2*alpha*s)/D**2,
                                 rel_tol=2e-14), "integrated inverse")
    # Noncommuting constant matrices in the Wronskian formula.
    for n in range(1, 60):
        J = sy.Matrix([[n, 1], [0, n+2]])
        D = sy.Matrix([[2, n], [n, 1+n*n]])
        def inv2(M):
            a, b, c, d = M
            return sy.Matrix([[d, -b], [-c, a]])/(a*d-b*c)
        A = J*D
        require(inv2(A.T*A) == inv2(D)*inv2(J.T*J)*inv2(D), "matrix order")
        require(inv2(A.T*A) != inv2(J.T*J)*inv2(D)**2, "wrong-order negative control")
    print("PASS  480 inverse-square components and 59 noncommuting matrix checks")


if __name__ == "__main__":
    algebra()
    rates()
    footprint()
    jacobi()
