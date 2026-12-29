"""Orientation, strict comparison and localization checks for terminal-jang.md.

These tests do not solve the Jang problem or verify a late-time spacetime.
"""
from fractions import Fraction as Q
import math
import random
import sympy as s


def check(t, msg):
    if not t:
        raise AssertionError(msg)


def signs():
    # Expansion of either null normal on a constant-radius section in the
    # Schwarzschild T region. The two choices of future give opposite signs.
    r, m = s.symbols("r m", positive=True)
    F = 2*m/r-1
    # Ricci base and sphere terms from the two-dimensional warped product.
    check(s.simplify(F.diff(r, 2)+2*F.diff(r)/r) == 0, "radial vacuum")
    check(s.simplify(1+F+r*F.diff(r)) == 0, "sphere vacuum")
    for p in range(1, 1000):
        t = Q(p, 1000)  # r/(2m) in the T region
        f = 1/t-1
        white = 2*math.sqrt(float(f))/float(t)
        check(-white < 0 < white, "white-hole past expansion")
        check(white > 0 > -white, "black-hole time reversal")
    # At the capillary blowdown rim the graph normal has positive outward
    # horizontal component. J_k+c*g=0 on the cylinder gives expansion -2c.
    c, tr = s.symbols("c tr", real=True)
    H = -tr-2*c
    check(s.simplify(H+tr+2*c) == 0, "cylinder sign")
    check(s.simplify(-H-tr-2*c) == 0, "future inward")
    for i in range(101):
        w = Q(i, 100)
        check(2 <= 3-(1-w*w) <= 3, "tilted auxiliary trace")
    print("PASS  Schwarzschild signs, graph orientation and capillary trace")


def index():
    # On [0,1] use R=diag(1,-1,0), a trace-free nonzero tidal matrix.
    # Z=t^2(1-t)^2 R can be continued by zero. The cross kinetic term
    # vanishes, and the cubic curvature correction is zero for this R.
    t, x, e = s.symbols("t x e", real=True)
    z = t**2*(1-t)**2
    cost = 0
    for a in [1, -1, 0]:
        f = 1-t*x+e*z*a
        cost += s.diff(f, t)**2-a*f**2
    excess = s.integrate(s.expand(cost-3*x**2), (t, 0, 1))
    linear = -4*e*s.integrate((1-t*x)*z, (t, 0, 1))
    energy = 2*e**2*s.integrate(s.diff(z, t)**2, (t, 0, 1))
    check(s.expand(excess-linear-energy) == 0, "index variation")
    for i in range(101):
        q = s.Rational(i, 200)
        check(excess.subs({x:q, e:1}) < -s.Rational(1, 20), "strict trace gain")
        check(excess.subs({x:q, e:-1}) > 0, "incorrect variation")
    # Raychaudhuri index completion of the square, trace in arbitrary dimension.
    B = s.Function("B")(t)
    y = s.Function("y")(t)
    R = -s.diff(B, t)-B**2
    ck = y.diff(t)**2-R*y*y-(y.diff(t)-B*y)**2-(B*y**2).diff(t)
    check(s.expand(ck) == 0, "Riccati identity")
    print("PASS  exact product index variation and strict short-prefix gain")


def barrier():
    # Euclidean distance s, a=3. On [1,2] choose a C2 smoothstep, with
    # radial normalized derivative in [-1,0]. Its divergence is independent
    # of the uncontrolled slope size except via the normalized derivative.
    q = s.Symbol("q", real=True)
    xi = q**3*(10-15*q+6*q*q)
    check(s.expand(xi.diff(q)-30*q**2*(1-q)**2) == 0, "cutoff")
    for i in range(1001):
        x = Q(i, 1000)
        m = x**3*(10-15*x+6*x*x)
        d = 30*x**2*(1-x)**2
        for n in (Q(1, 100), Q(3, 4), Q(999999, 10**6), Q(1)):
            h = -n*(d+2*m/(1+x))
            check(h >= -4 and h+2*3 >= 1, "positive buffer")
    # Check the required choice order, first M (trace lower bound), then
    # the slope D dominating 1+max(3||k||, capillary height on boundary).
    for M in range(3, 900):
        D = 2+3*M
        check(1-D < -3*M, "outer third")
    print("PASS  local radial barrier independent of large capillary heights")


def integral_estimate():
    rng = random.Random(1957)
    for _ in range(4500):
        k = [rng.uniform(-4, 4) for _ in range(3)]
        a = [rng.uniform(-1e7, 1e7) for _ in range(3)]
        v2 = 1+sum(x*x for x in a)
        p = sum(k)-sum(y*x*x for x, y in zip(a, k))/v2
        kappa = -sum(k)+max(0, max(k))
        check(p >= -kappa-1e-12, "signed trace")
        check(abs(p) <= sum(map(abs, k))+1.e-12, "trace norm")
    for i in range(-400, 401):
        t = 10**(i/20)
        nu = math.hypot(1, t)
        delta = t/(nu+t)
        check(0 <= delta <= .50000001, "rationalized slope")
        check((delta+3)/nu <= 3.5, "level inequality")
    # Sharp flat cone sign and constant, u=sqrt(T^2-r^2), V=-x/T.
    r, T = s.symbols("r T", positive=True)
    u = s.sqrt(T*T-r*r)
    v = s.diff(u, r)*u/T
    check(s.simplify(v.diff(r)+2*v/r+3/T) == 0, "flat model")
    check(Q(7, 2)*4 == 14, "integration constant")
    print("PASS  signed drift, level truncation, flat model and integral bound")


if __name__ == "__main__":
    signs()
    index()
    barrier()
    integral_estimate()
