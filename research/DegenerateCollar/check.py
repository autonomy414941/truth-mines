"""Exact algebra checks for the degenerate horizon argument.

Python 3.11+, SymPy. These do not implement the geometric theorem.
"""
from math import isqrt

from sympy import (Function, Matrix, Rational as Rat, diag, diff, expand,
                   factor, eye, simplify, sqrt, symbols, zeros)


def equal(actual, expected, subject):
    defect = actual - expected
    if hasattr(defect, 'rows'):
        exact = defect.applyfunc(simplify)
        if exact == zeros(defect.rows, defect.cols):
            return
    else:
        exact = simplify(defect)
        if exact == 0:
            return
    raise AssertionError(f"{subject}, error {exact}")


def commutator():
    # R acts as D on scalar functions and obeys R Y - Y R = H.
    # First check the conjugated radial terms as differential operators.
    s = symbols('s', real=True)
    l = Function('l')(s)
    u = Function('u')(s)
    def A(w):
        return diff(w, s, 2)
    def B(w):
        return -2*l*diff(w, s)-diff(l, s)*w
    expected = (-4*diff(l, s)*A(u)-4*diff(l, s, 2)*diff(u, s)
                - diff(l, s, 3)*u)
    equal(expand(A(B(u))-B(A(u))), expected, "radial commutator")
    # Fourier action of -Y^2+A0+l^2 after the unitary removal of Y from R.
    k, m, angular = symbols('k m angular', real=True)
    from sympy import exp
    h = exp(s)*m
    V = (k+h)**2-angular+l*l
    equal(V*B(u)-B(V*u), 4*l*(h*(k+h)+l*diff(l, s))*u,
          "angular and zeroth-order commutator")
    # Strict positivity margin for any kappa in [0,1).
    t = symbols("t", positive=True)
    kappa = 1-t
    beta = Rat(1, 2)-t/4
    alpha = (Rat(1, 2)+beta)/2
    equal(4*beta*(1-beta)-kappa**2, t*(8-5*t)/4, "multiplier margin")
    equal(alpha-beta, t/8, "weight margin")
    equal(1-2*alpha, t/4, "growth below cap")
    print("Commutator and three strict multiplier margins passed")


def normalized_inverse():
    # Three spatial slots, arbitrary symmetric changes in the frame and b.
    gamma, rho, f = symbols('Gamma rho f', nonzero=True)
    b = Matrix(symbols('b0:3'))
    h = Matrix([[4, -2, 1], [-2, 8, -3], [1, -3, 9]])
    g = zeros(5)
    g[0, 0] = rho**2 * f
    g[1, 0] = g[0, 1] = gamma
    g[0, 2:], g[2:, 0], g[2:, 2:] = rho*b.T, rho*b, h
    inv = zeros(5)
    inv[1, 0] = inv[0, 1] = 1/gamma
    inv[1, 1] = rho**2*((b.T*h.inv()*b)[0]-f)/gamma**2
    inv[2:, 1] = -rho*h.inv()*b/gamma
    inv[1, 2:] = inv[2:, 1].T
    inv[2:, 2:] = h.inv()
    equal(g*inv, eye(5), "normalized metric inverse")
    c = symbols("c", positive=True)
    at_zero = (b.T*h.inv()*b)[0]-gamma*c
    equal((gamma/c)*inv[1, 1].subs(f, at_zero)/rho**2, 1,
          "normalized radial coefficient")
    # Compare the operator in (u,rho,x) against its stationary restriction.
    p, omega = symbols('p omega')
    xi = Matrix(symbols('xi0:3'))
    cov = Matrix([-omega, -p/rho, *xi])
    q = (gamma/c)*(cov.T*inv*cov)[0]
    k = (xi.T*h.inv()*b)[0]
    symbol = (((b.T*h.inv()*b)[0]-f)*p**2/(gamma*c) +
              2*(omega/rho+k)*p/c + (gamma/c)*(xi.T*h.inv()*xi)[0])
    equal(q, symbol, "stationary mixed symbol on both sides")
    print("Gaussian inverse and full restricted symbol passed")


def mp():
    # Equations (208)-(211) of arXiv:0806.2051, with g=0, r_+^2=ab.
    a, b, x = symbols('a b x', positive=True)
    radius = sqrt(a*b)
    L = a+b
    sigma = a*b+a**2*(1-x)+b**2*x
    A, B = radius**2+a*a, radius**2+b*b
    omega = Matrix([a/A, b/B])
    equal(omega, Matrix([1/L, 1/L]), "physical MP slope")
    vector = Matrix([b*A*x, a*B*(1-x)])
    G = (diag(A**2*x, B**2*(1-x))+vector*vector.T/radius**2)/sigma
    v = Matrix([x, 1-x])
    equal(G, L**2/sigma*(diag(a*a*x, b*b*(1-x))+a*b*v*v.T), "MP angular block")
    gamma = sigma*radius**2/(A*B)
    c = 4*radius**2/(A*B)
    K = Matrix([2*a*radius/A**2, 2*b*radius/B**2])
    equal(gamma, sigma/L**2, "MP Gamma")
    equal(c, 4/L**2, "MP c")
    equal(K, 2*radius/L**2*Matrix([1/a, 1/b]), "MP K")
    s2 = factor((omega.T*G*omega)[0])
    k2 = factor((K.T*G*K)[0])
    ks = factor((omega.T*G*K)[0])
    ratio = factor((k2-ks**2/s2)/(c*gamma))
    den = a*b+(a-b)**2*x*(1-x)
    equal(ratio, (a-b)**2*x*(1-x)/den, "physical MP twist ratio")
    equal(1-ratio-4*a*b/L**2, a*b*(a-b)**2*(1-2*x)**2/(den*L**2),
          "uniform MP gap")
    for u in (0, 1):
        equal(ratio.subs(x, u), 0, "MP axis")
    # A different stationary line in exactly the same horizon data can fail.
    t = Matrix([1, sqrt(2)/12])
    test = (k2-(t.T*G*K)[0]**2/(t.T*G*t)[0])/(c*gamma)
    excess = simplify(test.subs({a: 4, b: 1, x: Rat(1, 10)}) - 1)
    if not (excess > 0):
        raise AssertionError("lost counterexample with changed angular line")
    print("All physical extremal MP spins, both axes and changed-slope control passed")


def ring():
    # Equations (5.1)-(5.5),(5.8) of arXiv:0803.2998.
    a, ell = symbols('a ell', positive=True)
    omega_psi = 1/(sqrt(2)*ell)
    omega_phi = 1/(2*sqrt(2)*a)-omega_psi
    S = Matrix([omega_phi+omega_psi, ell*omega_psi])
    v = Matrix([1, 1/(2*a)])
    G = 4*a*a*v*v.T+diag(0, 2)
    c, gamma = 1/(2*a*a*sqrt(2)), 1/(2*sqrt(2))
    K = Matrix([c, 0])
    ratio = ((K.T*G*K)[0]-(K.T*G*S)[0]**2/(S.T*G*S)[0])/(c*gamma)
    equal(G.det(), 8*a*a, "ring block determinant")
    equal((S.T*G*S)[0], 3, "angular line")
    equal(ratio, Rat(4, 3), "supercritical extremal ring")
    print("Extremal ring obstruction B = 4/3 passed")


def record_jumps():
    # Irrational ratio sqrt(2), exact nearest integer arithmetic.
    def comparison(x, y):
        a, b = x
        c, d = y
        # Sign of |a-b*sqrt(2)|^2 - |c-d*sqrt(2)|^2.
        u, v = a*a+2*b*b-c*c-2*d*d, 2*(a*b-c*d)
        if v == 0:
            return u
        if v > 0:
            return -1 if u <= 0 else u*u-2*v*v
        return 1 if u >= 0 else 2*v*v-u*u
    old = (1, 0)
    count = 0
    for n in range(1, 2001):
        candidates = [(n, isqrt(n*n//2)), (n, isqrt(n*n//2)+1), (n, n)]
        new = old
        for m in candidates:
            if comparison(m, new) < 0:
                new = m
        if n > 1 and new != old:
            if old[0]*new[1] == old[1]*new[0]:
                raise AssertionError("collinear jump")
            if comparison(((2*n-1)*old[0], (2*n-1)*old[1]), (0, 1)) < 0:
                raise AssertionError("record lower bound")
            count += 1
        old = new
    if count == 0:
        raise AssertionError("empty jump test")
    print(f"{count} irrational record jumps checked through radius 2000")


if __name__ == '__main__':
    commutator()
    normalized_inverse()
    mp()
    ring()
    record_jumps()
