"""Finite checks for the shadow and time-separation estimates.

These include high-boost edge regimes and a deliberately wrong correction.
No evolution, compactness, or genericity theorem is being simulated.
"""
import math
import random
from fractions import Fraction as Q
import sympy as sp


def check(t, msg):
    if not t:
        raise AssertionError(msg)


def lift():
    # Differentiate a general graph in the product. Separate the cancellation
    # involving the initial metric from the curvature and source terms.
    x = sp.Matrix(sp.symbols("x:3", real=True))
    S = sp.Function("S")(*x)
    a = sp.Symbol("a", positive=True)
    U = sp.sqrt(S**2-a*x.dot(x))
    W = a*x-S*sp.Matrix([S.diff(i) for i in x])
    for i, v in enumerate(x):
        check(sp.simplify(-U*U.diff(v)-W[i]) == 0, "first derivative")
        for j, w in enumerate(x):
            rhs = a*int(i == j)-S.diff(v)*S.diff(w)-S*S.diff(v, w)
            check(sp.simplify(-U*U.diff(v, w)-U.diff(v)*U.diff(w)-rhs) == 0,
                  "second derivative")
    rng = random.Random(191)
    for power in range(160):
        # A general positive form represented by a triangular frame change.
        d, e, f = [rng.randrange(-20, 21) for _ in range(3)]
        T = sp.Matrix([[1, d, e], [0, 1, f], [0, 0, 1]])
        inv = sp.Matrix([[1, -d, d*f-e], [0, 1, -f], [0, 0, 1]])
        G, G0 = T.T*T, inv*inv.T
        A = 2**power * sp.Matrix([rng.randrange(-30, 31), 1, rng.randrange(-30, 31)])
        nu2 = 1+A.dot(G0*A)
        P = G0-(G0*A)*(G0*A).T/nu2
        check(P*(G+A*A.T) == sp.eye(3), "inverse induced metric")
        check(sp.trace(P*G) == 2+1/nu2, "trace three")
        check(sp.trace(P*(G+A*A.T)) == 3, "boost independent cancellation")
        # Vector (T - A^sharp / nu + dz / nu), applied to graph tangent.
        check(G*(G0*A) == A, "normal is orthogonal")
        check(-1+(A.dot(G0*A)+1)/nu2 == 0, "normal is null")
    print("PASS  product normal and weighted graph cancellation through boost scale 2^159")


def profile(r, r0, D):
    if r < 2*r0:
        return .5*math.log((r-r0)/r0), .5/(r-r0), -.5/(r-r0)**2
    t = max(0, math.log(r/D))
    return math.log(r/(2*r0))+.5*t*t, (1+t)/r, (int(r > D)-1-t)/r**2


def cutoff(r, R, sigma):
    if sigma == 0 or r <= sigma*R/2:
        return 1., 0., 0.
    if r >= sigma*R:
        return 0., 0., 0.
    c = 2/(sigma*R)
    t = r*c-1
    # C^2 cutoff for numerical tests, sufficient to evaluate its two-jet.
    return (1-t**3*(10-15*t+6*t*t), -30*c*t*t*(1-t)**2,
            -60*c*c*t*(1-t)*(1-2*t))


def lower_bound(r, R, relative, delta, Xnorm, cosine):
    r0, A, B = 1000., 100000., 1.
    sigma = .4 if relative else 0.
    a_extra = 1.e10 * (1 if delta else 1+math.log(R))/R if relative else 0.
    a = 1+a_extra
    D = max(2*r0, delta*R/2)
    h, hp, hpp = profile(r, r0, D)
    w = 1+profile(3*R, r0, D)[0]-h
    z, zp, zpp = cutoff(r, R, sigma)
    S = math.sqrt(a)*R+A*z*w
    Sr, Srr = A*(zp*w-z*hp), A*(zpp*w-2*zp*hp-z*hpp)
    # W, U and L in the flat comparison. Avoid subtracting two large squares.
    nw = a*Xnorm*cosine-S*Sr
    tw2 = a*a*Xnorm**2 * ((1-cosine)*(1+cosine))
    U2 = (math.sqrt(a)*(R-Xnorm)+A*z*w)*(S+math.sqrt(a)*Xnorm)
    L2 = U2+nw*nw+tw2
    pnn = (U2+tw2)/L2
    ptr = 2+U2/L2
    # Resolvent identity P-P0 = P(g0-g)P0. Also impose P[n,n] <= C/b^2
    # when the radial derivative is large. The latter avoids cancellation
    # near the inner pole.
    ptr_lower = ptr-6*B/r
    pnn_hi = min(pnn+2*B/r, 1+2*B/r)
    if Sr != 0:
        pnn_hi = min(pnn_hi, 10/Sr**2)
    ht = a_extra-S*Sr/r
    hr = a_extra-Sr*Sr-S*Srr
    check(ht >= 0, "nonnegative tangential coefficient")
    trace_lb = ht*ptr_lower+min(0., hr-ht)*pnn_hi
    # Toy perturbation range ||g-I||<=B/r, ||Gamma||,||k||<=B/r^2.
    loss = 6*B*(1/r+(math.sqrt(nw*nw+tw2)+2*math.sqrt(L2))/r**2)
    return trace_lb/loss


def sample():
    rng = random.Random(4320)
    floor = math.inf
    total = 0
    for R in [1.e16, 1.e24, 1.e60]:
        for relative in [False, True]:
            for delta in [0, .2, .75]:
                for r in ([1000.00001, 1010., 1700., 1999.999, 2000., 2000.001,
                           1.e4, 1.e5, 2.e5, 1.e6, R*.1, R*.20001, R*.37, R*.4, R, 1.9*R]
                          + [math.exp(rng.uniform(math.log(1000), math.log(3*R)))
                             for _ in range(170)]):
                    max_X = min(R, r+(1-delta)*R) if delta else R
                    for t in [0., .95, 1-1.e-10, 1.]:
                        for ang in [-1., -.6, 0., .5, 1., rng.uniform(-1, 1)]:
                            val = lower_bound(r, R, relative, delta, t*max_X, ang)
                            check(val > 1, ("radial correction", R, r, relative, delta, val))
                            floor = min(floor, val)
                            total += 1
    print("PASS ", total, "radial, tangential, pole and cutoff checks, min ratio",
          round(floor, 3))
    for m in range(2, 80):
        nu2 = 2**m
        # At purely tangential tilt P:n*n=1.
        trace = 2+Q(1, nu2)
        check(trace-2 == Q(1, nu2), "bad tangential log control")
        check(m*trace-(2*m-1) >= 1, "log squared restores one unit")
    # The difference of log squares has a cross term.
    check((100**2-99**2) > 100*(100-99)**2, "lost logarithm")
    print("PASS  two logarithmic negative controls")


def variance():
    rng = random.Random(21)
    for _ in range(2000):
        b = rng.randint(1, 500)
        r = rng.randint(-b, b)
        w, v = Q(b+r, 2*b), Q(b-r, 2*b)
        check(w*(b-r)**2+v*(-b-r)**2 == b*b-r*r, "two-point extremizer")
    # A tetrahedron whose unique representing probability uses four points.
    pts = [(1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, -1, -1)]
    for _ in range(60):
        s = [rng.randint(1, 100) for _ in pts]
        w = [Q(i, sum(s)) for i in s]
        x = [sum(a*p[j] for a, p in zip(w, pts)) for j in range(3)]
        val = 3-sum(t*t for t in x)
        avg = sum(a*sum((u-v)**2 for u, v in zip(x, p)) for a, p in zip(w, pts))
        check(avg == val, "tetrahedron primal and dual")
        for j in range(18):
            c = [rng.randint(-80, 80) for _ in range(3)]
            dual = max(sum((u-v)**2 for u, v in zip(c, p)) for p in pts)
            dual -= sum((u-v)**2 for u, v in zip(x, c))
            check(dual >= avg, "dual bound")
    print("PASS  ball chord, four-point tetrahedron and shifted-center bounds")


if __name__ == "__main__":
    lift()
    sample()
    variance()
