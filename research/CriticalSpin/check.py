"""Exact computations for the critical orbit, spin and weights."""
from random import Random

import sympy as s


def require(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


def zero(expr, tag):
    require(s.cancel(expr) == 0, tag)


def matrix():
    x, a, b = s.symbols('x a b')
    q = a + b*x - x**2
    u = s.Function('u')(x)
    c = u*q*u.diff(x, 2) + u*q.diff(x)*u.diff(x) - q*u.diff(x)**2 + 2*u**2
    zero(u*c.diff(x, 2) - u.diff(x)*c.diff(x) + u.diff(x, 2)*c
         - u**3/q**2*(q**3*u.diff(x, 3)/u).diff(x), 'fourth order reduction')
    gen = Random(339)
    z = s.Matrix([1, 0])
    count = 0
    for i in range(32):
        # Use z-coordinate derivatives. Satisfy the scalar and tt
        # conditions by solving for one entry of the first derivative.
        u = s.Rational(i+2, i+1)
        du = s.Rational(gen.randrange(-9, 10), 11)
        g = s.Matrix([[3+(i % 3), gen.randrange(-2, 3)], [0, 4+(i % 5)]])
        g[1, 0] = g[0, 1]
        h = g.det()
        q = u*h
        r = g.inv()
        k = s.symbols('k')
        m = s.Matrix([[gen.randrange(-5, 6), gen.randrange(-4, 5)], [0, k]])
        m[1, 0] = m[0, 1]
        dh = h*(r*m).trace()
        ddu = (g[0, 0]/u - 2 - dh*du)/h
        residual = (r*m).det() + g[0, 0]/(u*q) - 2*ddu/u + (du/u)**2
        sol = s.solve(residual, k)
        if not sol:
            continue
        m, dh, ddu = [obj.subs(k, sol[0]) for obj in (m, dh, ddu)]
        dq = du*h + u*dh
        m2 = g*(-z*z.T*g/u - dq*r*m + q*(r*m)**2)/q
        require(m2 == m2.T, 'symmetric evolution')
        gpoly = g+x*m+x**2*m2/2
        upoly = u+x*du+x**2*ddu/2
        zero((upoly*gpoly.det()).diff(x, 2).subs(x, 0)+2, 'Q second derivative')
        p = upoly*gpoly
        bmat = (u*p.diff(x, 2)-du*p.diff(x)+ddu*p).subs(x, 0)
        require(bmat == s.diag(0, 1), 'matrix equation')
        count += 1
    require(count >= 25, 'jet count')
    print('fourth order identity and', count, 'matrix jets')


def rotation():
    gen = Random(276)
    eta = s.Matrix([1, 0])
    for i in range(36):
        # Independent arclength jets satisfying the torus equation,
        # scalar equation, V=0 and V'=0.
        u = s.Rational(i+3, i+2)
        du = s.Rational(gen.randrange(-7, 8), 7)
        a, b = s.Integer(gen.randrange(1, 5)), s.Integer(gen.randrange(-4, 5))
        g = s.Matrix([[u+b*b/a, b], [b, a]])
        dg = s.Matrix([[0, gen.randrange(-8, 9)], [0, gen.randrange(-8, 9)]])
        dg[1, 0] = dg[0, 1]
        dg[0, 0] = du+2*b*dg[0, 1]/a - b*b*dg[1, 1]/a**2
        inv = g.inv()
        dinv = -inv*dg*inv
        zero(u*inv[0, 0]-1, 'V')
        zero(du*inv[0, 0]+u*dinv[0, 0], 'V prime')
        l = inv*dg/2
        ddu = g[0, 0]/u-2-l.trace()*du
        dl = -(l.trace()+du/u)*l - eta*eta.T*g/(2*u**2)
        ddg = 2*dg*l + 2*g*dl
        ddinv = -inv*ddg*inv + 2*inv*dg*inv*dg*inv
        vpp = ddu*inv[0, 0]+2*du*dinv[0, 0]+u*ddinv[0, 0]
        cov = u*dg*inv*eta-du*eta
        omega = cov.dot(inv*cov) + g[0, 0]*inv[0, 0]-1
        zero(omega-u*vpp, 'rotation')
    e = s.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    j = []
    for a in range(3):
        for b in range(a, 3):
            mat = s.zeros(3)
            mat[a, b] = mat[b, a] = 1
            if a == b:
                if a == 2:
                    continue
                mat[2, 2] = -1
            c = s.I*(e*mat + mat*e.T)
            j.append([c[0, 0], c[0, 1], c[0, 2], c[1, 1], c[1, 2]])
    y = s.symbols('y')
    zero(s.Matrix(j).charpoly(y).as_expr()-y*(y**2-1)*(y**2-4), 'spin')
    print('36 angular rotation identities and five trace-free spin shifts')


def string():
    t, z, r = s.symbols('t z r', real=True)
    # Arclength element sqrt(1+t²) dt/sqrt(1-t²), t=cos(theta).
    g11 = 4*(1-t**2)/(1+t**2)
    g = s.Matrix([[g11, -g11], [-g11, g11+s.Rational(4, 3)]])
    u = 1+t**2
    v = u*g.inv()[0, 0]-1
    zero(v-t**2*(3-t**2)/(2*(1-t**2)), 'Kerr string potential')
    d2 = (u*v.diff(t, 2)/2).subs(t, 0)
    zero(d2-s.Rational(3, 2), 'string oscillation')
    # Recompute the scaled Gram derivative on the equator.
    gram = s.Matrix([[-1+2/r, -2/r, 0],
                     [-2/r, r**2+1+2/r, 0], [0, 0, 1]])
    a = s.Matrix([1, s.Rational(1, 2), 0])
    b = s.Matrix([0, -s.Rational(1, 2), 1/s.sqrt(3)])
    basis = a.row_join(b)
    det = s.cancel((basis.T*gram*basis).det()/(r-1)**2)
    first = -det.diff(r).subs(r, 1)/(s.Rational(1, 4)*b.dot(gram.subs(r, 1)*b))
    zero(first-s.Rational(1, 2), 'first transverse coefficient')
    threshold = s.expand((2*s.sqrt(2)-1)**2*d2/(8*first))
    zero(threshold-s.Rational(3, 8)*(9-4*s.sqrt(2)), 'product floor')
    p, q = 1, 0
    for _ in range(80):
        p, q = 7*p+8*q, 6*p+7*q
        require(3*p*p-4*q*q == 3, 'Pell')
    require({i % 4 for i in (3*k*k-4*m*m for k in range(4) for m in range(4))}
            == {0, 3}, 'residues')
    print('Kerr string, 80 Pell pairs, exact threshold and congruences')


def weights():
    t, r = s.symbols('t r', positive=True)
    a = r/s.sqrt(2)
    i1 = (a + s.integrate(r**2/t**2-1, (t, a, r))
          + s.integrate(1-r**2/t**2, (t, r, 1)))
    zero(i1 - (1-(4-2*s.sqrt(2))*r+r**2), 'rate 1')
    i2 = a+s.integrate(r**2/t**2-1, (t, a, 1))
    zero(i2-(2*s.sqrt(2)*r-r**2-1), 'rate 2')
    b, p, h, u = s.symbols('b p h u', positive=True)
    pst = b*h*h/2
    potential = -2*b*h + b*h*u + 2*p/(h*u)
    zero(potential-(b*h*(u+1/u-2)+2*(p-pst)/(h*u)), 'radial well')
    zero(potential.diff(u, 2).subs({u: 1, p: pst})/2 - b*h, 'second rate')
    print('both integrated weights and the radial oscillator coefficient')


if __name__ == '__main__':
    matrix()
    rotation()
    string()
    weights()
