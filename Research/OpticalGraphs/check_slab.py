"""Structural tests of slab.tex and the independent compact-past audit.

Run with Python 3 and SymPy. No test here infers genericity or proves the estimates.
"""
import math
import random
import sympy as sp

rng = random.Random(134230)
R = sp.Rational


def exact_graph():
    """Check the graph identity in a moving, sheared observation chart."""
    for _ in range(128):
        a = R(rng.randrange(1, 27), 5)
        l = sp.Matrix([[1+R(rng.randrange(20), 10), R(rng.randrange(-4, 5), 5)],
                       [0, 1+R(rng.randrange(20), 10)]])
        gam = l.T * l
        b = sp.Matrix([R(rng.randrange(-9, 10), 4) for _ in range(2)])
        base = sp.eye(4)
        base[0, 0] = base[1, 1] = 0
        base[0, 1] = base[1, 0] = -a
        base[2:4, 2:4] = gam
        shift = sp.eye(4)
        shift[2:4, 0] = -b
        g = shift.T * base * shift
        # Start with a random timelike vector and its orthogonal complement.
        U, V = R(rng.randrange(4, 16), 3), R(rng.randrange(4, 16), 3)
        ang = l.inv() * sp.Matrix([R(rng.randrange(-2, 3), 7) for _ in range(2)])
        time = sp.Matrix([U, V, *(b * U + ang)])
        assert (time.T * g * time)[0] < 0
        J = sp.Matrix.hstack(time, sp.Matrix([0, 1, 0, 0]),
                             sp.Matrix([0, 0, 1, 0]), sp.Matrix([0, 0, 0, 1]))
        for j in range(1, 4):
            J[:, j] -= time * (time.T*g*J[:, j])[0] / (time.T*g*time)[0]
        shear = sp.eye(4)
        shear[1, 2], shear[3, 1] = R(rng.randrange(-9, 9), 3), R(1, 5)
        shear[0, 1], shear[0, 2] = R(1, 50000), R(-1, 50000)
        J = J * shear
        G = (J.T * g * J).inv()
        assert G[0, 0] < 0
        du, dv = J[0, :].T, J[1, :].T
        lam = du[0] / dv[0]
        DW = -du[1:, :] + lam*dv[1:, :]
        assert a*(DW.T*G[1:, 1:]*DW)[0] == 2*lam
        r = sp.Matrix([R(rng.randrange(-18, 18), 5) for _ in range(2)])
        dv_dt = J.inv()[0, :]
        vprime = (dv_dt*sp.Matrix([1, 0, *r]))[0] / dv_dt[1]
        T = sp.Matrix([-1, vprime, *(-r)])
        assert (J.inv()*T)[0] == 0
        speed_sq = (T.T*g*T)[0]
        assert speed_sq == 2*a*vprime + ((b-r).T*gam*(b-r))[0] > 0
        assert (dv_dt*sp.Matrix([1, 0, *b]))[0] / dv_dt[1] > 0
    print("128 inverse-metric, Hamilton-Jacobi and frozen-flow jets")


def flat():
    Y, V, P, w, z = sp.symbols("Y V P w z", real=True)
    D = 1-Y-P*V
    dV = sp.Matrix([1, V**2/2, V, 0])/D
    g = sp.eye(4)
    g[0, 0] = g[1, 1] = 0
    g[0, 1] = g[1, 0] = -1
    assert sp.simplify((dV.T*g*dV)[0]) == 0
    assert sp.simplify((g*dV)[0]/V**2 + 1/(2*D)) == 0
    # z=(X-P)/sqrt(2) at fixed spatial coordinate. Solve explicitly on v=w.
    W = ((1-Y)/w - sp.sqrt(2)*z/(2*w**2))/(1+1/(2*w**2))
    A = 2*D.subs({P: -W-sp.sqrt(2)*z, V: -1/w})
    assert sp.simplify(sp.diff(W, w)+A*(sp.diff(W, Y)**2+sp.diff(W, z)**2)/2) == 0
    print("flat graph, including the longitudinal spatial derivative")


def folded():
    """Use independent parameters to make arbitrarily many small v reversals.
    Each segment has u speed -1. The transverse cost is chosen first and
    the negative v increments are constrained by the exact speed sign.
    """
    reversals = 0
    worst = 0.
    for j in range(220):
        count = rng.randrange(2, 421)
        length = 10**rng.uniform(-7, 1)
        ds = 1/count
        ar = [10**rng.uniform(-8, 0) for _ in range(count)]
        alpha = sum(ar)*ds
        B = 10**rng.uniform(-1, 8)
        ht = 0.
        total = pos = neg = 0.
        for v0 in ar:
            a = v0*rng.uniform(.5, 2.)
            db = v0*math.sqrt(length)*B*rng.random()
            if rng.random() < .7 and ht > 0:
                delta = -rng.random()*min(ht, ds*db**2/(2*a))
                reversals += 1
            else:
                delta = (length-ht)*rng.random()
            pos += max(0., delta)
            neg += max(0., -delta)
            ht += delta
            assert 0 <= ht <= length*(1+1e-12)
            total += math.sqrt(2*a*delta/ds + db**2)*ds
        assert neg <= alpha*length*B**2
        assert pos <= length+neg+1e-11*length*count
        bound = 2*math.sqrt(length*alpha)+3*math.sqrt(length)*alpha*B
        assert total <= bound*(1+1e-10)
        worst = max(worst, total/bound)
    print("220 folded paths,", reversals, "negative increments, max ratio", worst)


def mesh():
    """Check mesh costs with exponential, dyadic and critical exponents."""
    for _ in range(96):
        m = rng.randrange(1, 500)
        widths = [10**rng.uniform(-11, 1) for _ in range(m)]
        h = sum(widths)
        energies = [10**rng.uniform(-9, 9) for _ in range(m)]
        alpha = 10**rng.uniform(-11, 1)
        cost = sum(math.sqrt(ell*alpha)+alpha*math.sqrt(ell*e)
                   for ell, e in zip(widths, energies))
        assert cost <= (math.sqrt(m*alpha*h)+alpha*math.sqrt(h*sum(energies)))*(1+1e-11)
    # On [n,2n], n=2^j. Evaluate truncations and borderline terms.
    for nu, power in [(2., 0.), (1.1, .09), (2., 1.), (1., -1.), (1.5, .7)]:
        rates = []
        for i in (6, 7):
            n = 2.**i
            A = n**(-nu)
            E = n**(2*power+1)
            rates.append((math.sqrt(n*A), A*math.sqrt(n*E)))
        assert math.isclose(rates[1][0]/rates[0][0], 2**((1-nu)/2))
        assert math.isclose(rates[1][1]/rates[0][1], 2**(power+1-nu))
    print("96 mesh sums and 5 dyadic threshold tests")


def ricci_jet():
    # Metric in the slab coordinates and two transverse factors. Compute
    # the full symbolic Ricci tensor before using the shear ODE.
    u, v, x, z, K = sp.symbols("u v x z K", real=True)
    X = (u, v, x, z)
    T, s = [sp.Function(k)(v) for k in ("T", "s")]
    H, J = [sp.Function(k)(v) for k in ("H", "J")]
    g = sp.diag(0, 0, sp.exp(2*H), sp.exp(2*J))
    g[0, 1] = g[1, 0] = -sp.exp(-K*v)
    gi = g.inv()
    C = [[[sp.simplify(sum(gi[l, k]*(
        sp.diff(g[j, k], X[i])+sp.diff(g[i, k], X[j])-sp.diff(g[i, j], X[k])
    )/2 for k in range(4))) for j in range(4)] for i in range(4)] for l in range(4)]
    for a in range(4):
        for b in range(4):
            ric = sum(sp.diff(C[i][a][b], X[i])-sp.diff(C[i][a][i], X[b])
                      +sum(C[i][i][k]*C[k][a][b]-C[i][b][k]*C[k][a][i]
                           for k in range(4)) for i in range(4))
            ric = ric.subs({sp.diff(H, v): -T+s, sp.diff(J, v): -T-s}).doit()
            assert sp.simplify(ric.subs(sp.diff(T, v), T**2+s**2-K*T)) == 0
    # A height-M spike of support length M^(-3) can add at most 1/M
    # to T while 0<T<1 and K=1. The pointwise candidate bound s^2<=T(1-T)
    # fails at the peak.
    for M in [4, 40, 400, 4000]:
        assert R(1, 4)+R(1, M) < 1 and M*M > R(1, 4)
    print("16 Rosen Ricci entries and unbounded peak-shear scaling")


def cylinder():
    T, p = sp.symbols("T psi", real=True)
    A = sp.Matrix([2*sp.exp(-p/2), -T*sp.exp(p/2)]).jacobian([T, p])
    g = sp.simplify(A.T * sp.Matrix([[0, -1], [-1, 0]]) * A)
    assert g == sp.Matrix([[0, -1], [-1, -T]])
    gi = g.inv()
    for k, target in enumerate([0, -sp.Rational(1, 2)]):
        assert (gi[k, 0]/2).subs(T, 0) == target
    s = sp.symbols("sigma", negative=True)
    f = (1-s)**(-2)
    assert sp.integrate(f, (s, -sp.oo, s)) == 1/(1-s)
    assert sp.simplify(sp.diff(f, s)/f-2/(1-s)) == 0
    print("Misner local isometry, sign at horizon and affine scale")


if __name__ == "__main__":
    exact_graph()
    flat()
    folded()
    mesh()
    ricci_jet()
    cylinder()
    print("all checks passed")
