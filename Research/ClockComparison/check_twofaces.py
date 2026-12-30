"""Rational graph identities and model tests for twofaces and layerclock."""
from fractions import Fraction as Q
from random import Random
import numpy as np

random = Random(522255)
I = np.eye(2, dtype=object)


def number():
    return Q(random.randint(-7, 7), random.randint(1, 9))


def v2():
    return np.array([number(), number()], dtype=object)


def matrix():
    m, n, p = number(), number(), number()
    return np.array([[m, n], [n, p]], dtype=object)


def exact():
    # All computations at a cut in angular normal coordinates.
    a = 1+abs(number())
    S = Q(1, 50)+abs(number())/10
    F = -S
    H = matrix()
    theta = H.trace()
    chi = a*H
    xi, nu, Z, P, R = v2(), v2(), v2(), v2(), v2()
    A = I-F*H
    X = xi-H@P
    dV = -Z/a
    p = Z-P
    Mprime = a*(theta*I-2*H)
    dot_theta = -a*(H@H).trace()
    dot_Mtheta = dot_theta*I+theta*Mprime
    assert np.array_equal(dot_Mtheta, -2*a*(H@H))
    gram = a*I+F*Mprime-F*a*theta*I-F*F*dot_Mtheta/2
    assert np.array_equal(gram, a*A.T@A)
    combined = Mprime-a*theta*I-F*dot_Mtheta
    assert np.array_equal(combined, -2*chi@A)
    # Simulate an angular graph with arbitrary Hessian for V and F.
    D2V, D2F = matrix(), matrix()
    av = number()
    da = a*(xi+nu)
    # Divergence of M Z at the graph where Z=-a(V) dV
    divZ = dV@(Mprime@Z-da-av*dV)-a*D2V.trace()
    divP = D2F.trace()+dV@(Mprime@P+da)
    divRfixed = number()
    divR = divRfixed+dV@(2*chi@X)
    kappa = number()
    C = -2*a*A@X
    raw = kappa-D2F.trace()+theta*(P@P)/2+F*divRfixed
    lower = raw+C@dV
    kappa_G = kappa-theta*(Z@Z)/2+(xi-nu)@Z-divZ
    claimed = kappa_G+divZ-divP+theta*(p@p)/2-S*divR
    assert lower == claimed
    # Abstract integrated data. E=integral |X|^2, cross=-2 integral A X
    E, cross = abs(number()), v2()
    J = (p+cross)/S-R
    l = p/S
    gram_int = S*(1+S*theta/2)*I
    for alpha in [Q(0), Q(1, 3), Q(3, 4), Q(1), number()]:
        integrated = E+alpha*cross@l+alpha**2*l@gram_int@l
        original = theta*(p@p)/2+R@p+E+alpha*p@J
        normalized = integrated+(1-alpha)*(
            (alpha+(1+alpha)*S*theta/2)*(p@p)/S+R@p)
        assert normalized == original
    assert np.array_equal(J, -(1+S*theta)*l-R+(cross+2*gram_int@l)/S)
    assert np.array_equal(2*chi@X+combined@l, 2*chi@(X-A@l))
    # At a clock hit, compute graph flux by product rule.
    mu, invk = 1+abs(number()), 1+abs(number())
    W = (mu*invk**2+Z@Z)/2
    t_hess = number()
    div_clock = kappa+(W-Z@Z)*theta+(xi-nu)@Z+invk*t_hess
    graph = kappa-theta*(Z@Z)/2+(xi-nu)@Z-div_clock
    assert graph == -mu*invk**2*theta/2-invk*t_hess
    # sigma_v=a theta, b_v=a(nu-xi), N_s V=-W/a
    density = kappa-W*theta+(nu-xi)@(a*dV)-div_clock
    assert density == -mu*invk**2*theta-invk*t_hess
    return (S, abs(lower))


def layer_test():
    # Discrete masses with deliberately widely separated scales.
    rng = np.random.default_rng(809)
    x = np.exp2(-np.arange(0, 512))
    for distribution in (x, x**0.31, 1/(1+np.arange(len(x)))**2,
                         np.exp2(-rng.uniform(0, 240, len(x)))):
        mass = np.cumsum(distribution[::-1])[::-1]
        for alpha in [0.125, 0.375, 0.875, 1.0]:
            layer = np.cumsum(mass*x**(-alpha))
            for j in [1, 4, 30, 210, 490]:
                direct = np.dot(distribution, np.maximum(x[j], x)**(-alpha))
                # Layer cake integral including the part above 1.
                formula = mass[0]+(1-2**(-alpha))*(layer[j]-layer[0])
                assert abs(direct-formula) < 4e-13*direct
                assert layer[j] <= direct/(1-2**(-alpha))*(1+1e-12)
            if alpha < 1:
                rhs = np.cumsum(mass*x**(-alpha))
                lhs = np.cumsum(x**(1-alpha)*np.cumsum(mass/x))
                assert np.all(lhs <= 1.00000001*rhs/(1-2**(alpha-1)))
        # Positive powers and slow variation, records for the last test.
        records = np.maximum.accumulate(mass*x**(-0.25))
        for j in np.flatnonzero(records == mass*x**(-0.25))[::3]:
            assert np.all(mass[:j+1] <= 1.00000001*mass[j]*(x[:j+1]/x[j])**0.25)


def test_fixed_levels():
    # kappa<0 via a constant shrinking angular scale exp(-u/2).
    # This tests the transport integration by parts independently
    # of the field equations.  s(u)=u+c, with the zero set included.
    import math
    for j in [0.1, 0.7, 0.97]:
        for c in [-0.15, 0., 0.04]:
            l = j-c
            if l >= 1:
                continue
            # Integral from 0 to l of exp(-u)(f'-f), f=u(1-u).
            from scipy.integrate import quad
            exact_boundary = math.exp(-l)*l*(1-l)
            result = quad(lambda u: math.exp(-u)*(1-2*u-u*(1-u)), 0, l)[0]
            assert abs(result-exact_boundary) < 1e-14


if __name__ == "__main__":
    vals = [exact() for _ in range(500)]
    print("500 exact graph, density, matrix and weight checks passed")
    print("Largest absolute lower boundary value", float(max(y for x, y in vals)))
    layer_test()
    test_fixed_levels()
    print("Dyadic layer identities, record comparisons and flux sign passed")
