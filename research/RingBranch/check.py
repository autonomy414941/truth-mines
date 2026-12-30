"""Exact auxiliary computations for the nonlinear ring construction (SymPy)."""
from sympy import Matrix, Poly, cancel, diff, factor, symbols

a, b, t = symbols('a b t')


def require(cond, label):
    if not cond:
        raise AssertionError(label)


def eq(p, q, label):
    require(cancel(p-q) == 0, label)


def factors(x):
    return [(v, j) for v, j in factor(x).as_powers_dict().items() if v.free_symbols]


def log_jac(rows, cols, evaluate):
    return Matrix([[factor(sum(n*evaluate(diff(v, x))/evaluate(v)
                               for v, n in factors(row))) for x in cols] for row in rows])


def positive_certificate(expr):
    # Test numerator AND denominator, including all multivariate factors.
    # The open square becomes a,b>0 in the new variables.
    sizes = []
    for v, mult in factors(expr):
        if v in (a-b, b-a):
            continue
        P = Poly(v, a, b)
        n, m = P.degree_list()
        lift = sum(c*a**i*b**j*(1+a)**(n-i)*(1+b)**(m-j)
                   for (i, j), c in P.terms())
        C = Poly(lift, a, b).coeffs()
        require(min(C) > 0 or max(C) < 0, (v, mult, C))
        if P.total_degree() > 2:
            sizes.append((mult, len(C)))
    require(expr != 0, 'nonzero determinant')
    return sorted(sizes)


def parameters():
    # Chen, Hong and Teo, (3.4), (3.6), (3.7), (4.3), scale one.
    d = 1-a*b
    f = 1-t*a-t*b+a*b
    g = a-t*b+a*b-t*a*a
    e = a+t*b-a*b-t*a*a
    bal = 2*a/(1+a*a)

    def at(y):
        return factor(y.subs(t, bal))

    J1 = ((a+b)**2*(1-a)**2*(2*b*(1-t)*(1-a)+(1-b)*f)**2
          / ((1-t)**3*d**3*g**3) * (2*t*(t-a)*(1+t)*(1-t*a)*e/f))
    J2 = 4*(a+b)**2*(1-a)**2/d**3 * 2*b*t*(1+t)*e/((1-t)*f*g)
    kap = ((a-b)**2*(1-t)**2*(1+a)**2/(16*(a+b)**2*(1-a)**2*e**2)
           * 2*d*f*g/(t*(1+t)*(1-b)))
    O = (t-a)*(1-t)*(1-t*a)*d*g/(2*t*(1+t)*f*e*(1-a)**2)
    O2 = (1+a)**2*b*(1-t)*d*g/(2*t*(1+t)*f*e*(a+b)**2)
    cone = (1+a)**2*(1-t)*(1+b)*g/((1-a)**2*(1+t)*(1-b)*e)
    q = (a-b)/d
    eq(at(cone), 1, 'balance')
    eq(at(diff(cone, t)), -2*(a+b)*(a*a+1)**2*d/(a*(1-a*a)**2*(1-b*b)),
       'balance transverse')
    eq(at(O), (1-a)*(1-b)/(4*(1+a)*(1+b)), 'Omega_psi')
    eq(at(O2/O), b*(1+a*a)**2/(a*(a+b)**2), 'h squared')
    eq(at(kap/O), (1-a*a)*(a-b)**2*d**2/(4*a*a*(a+b)**2*(1-b*b)),
       'surface gravity ratio')
    M = log_jac([q, J1, J2], [a, b, t], at)
    require(M[0, 2] == 0, 'q independent of t')
    col = M[1:, 0]-(M[0, 0]/M[0, 1])*M[1:, 1]
    rod = factor(cancel(-M[0, 1]*(col[0]*M[2, 2]-col[1]*M[1, 2])))
    N = log_jac([at(O2/O), at(kap/O)], [a, b], lambda y: y)
    horizon = factor(cancel(N[0, 0]*N[1, 1]-N[1, 0]*N[0, 1]))
    # Independently match the shorter sign proof in Bifurcation.lean.
    s, u, n = a+b, 1+a*b, a*b
    pol = (s**5*u+(9*u**2-8*n)*s**4+(11*u**3-8*n*u)*s**3
           + (3*u**4-16*n*u**2)*s**2+(24*s*u**3+8*u**4)*n-128*n**2*u*(2*s+u))
    den = a**2*b**2+a**2*b+a*b**2-6*a*b+a+b+1
    eq(rod, (a*a+1)**2*pol/(2*a*a*b*(a*a-1)**2*(a-b)*(a+b)*(b*b-1)*den),
       'rod factorization')
    num = a**4*b+a**3*b**2+a**3-6*a*a*b+a*b*b+a+b
    eq(horizon, 2*d*num/(a*b*(a*a-1)*(a-b)*(a*a+1)*(b*b-1)), 'intensity factorization')
    A, B = positive_certificate(rod), positive_certificate(horizon)
    print('Rod and intensity Jacobians, large factors (power, terms)', A, B)


def invariants():
    # PS in Durkee's parametrization, scale 1.
    x, y, l, n = symbols('x y l n')

    def H(x, y):
        return (1+l*l-n*n+2*l*n*(1-x*x)*y+2*x*l*(1-y*y*n*n)
                + x*x*y*y*n*(1-l*l-n*n))

    def G(x):
        return (1-x*x)*(1+l*x+n*x*x)

    X = -H(y, x)/H(x, y)
    Y = (x-y)**2*(1-n)**2/H(x, y)*(G(x)*diff(X, x)**2-G(y)*diff(X, y)**2)

    def det_at(i, j):
        d = {x: i, y: j}
        return factor(diff(X, x).subs(d)*diff(Y, y).subs(d)
                      - diff(X, y).subs(d)*diff(Y, x).subs(d))

    c, e = n*n+6*n+1, (1-n)**2*(1+n)
    eq(det_at(1, -1), 128*l**3*(n+1)*(l-n-1)**2*((l*c)**2-e**2)/(l+n+1)**12,
       'invariants at the double axis')
    exceptional = factor(det_at(1, 0).subs(l, e/c))
    P = cancel(exceptional * 32*(n+1)**9*(3*n+1)**6/((n-1)**7*c**4))
    C = Poly(P, n).all_coeffs()
    require(C == [89, 767, 1749, 1091, 331, 61, 7, 1], C)
    print('Killing invariants including the exceptional curve', C)


def norm():
    # Direct tangent-norm identity after setting the background twist to zero
    # by the unipotent congruence (translating twist potentials).
    s, t, w, r, x, y, i, j, eps = symbols('s t w r x y i j eps')
    f0 = Matrix([[s, t], [t, w]])
    df = Matrix([[r, x], [x, y]])
    dc = Matrix([i, j])
    f, c = f0+eps*df, eps*dc
    P = Matrix([[1, -c[0], -c[1]], [0, 1, 0], [0, 0, 1]])
    Phi = P.T*Matrix.diag(1/f.det(), f)*P
    A = Phi.subs(eps, 0).inv()*Phi.diff(eps).subs(eps, 0)
    B = f0.inv()*df
    eq((A*A).trace(), (B*B).trace()+B.trace()**2
       + 2*(dc.T*f0.inv()*dc)[0]/f0.det(), 'tangent norm')
    print('Jacobi field norm identity')


if __name__ == '__main__':
    parameters()
    invariants()
    norm()
