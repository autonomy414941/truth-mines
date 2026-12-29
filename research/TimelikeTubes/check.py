"""Exact identities for the null index and Pomeransky-Senkov calculation."""
from math import comb
from sympy import (Matrix, Poly, Rational as R, cancel, diff, expand,
                   factor, fraction, sign, symbols, together, zeros)

x, y, z, l, n, a, b, u, v = symbols("x y z l n a b u v")
d = 1-n
parameters = {l: a+b, n: a*b}


def eq(p, q, name):
    err = cancel(p-q)
    if err != 0:
        raise AssertionError((name, factor(err)))


def require(condition, name):
    if not condition:
        raise AssertionError(name)


def H(x, y):
    return 1+l*l-n*n+2*l*n*(1-x*x)*y+2*x*l*(1-y*y*n*n)+x*x*y*y*n*(1-l*l-n*n)


def D(z):
    return 1+l*z+n*z*z


def G(z):
    return (1-z*z)*D(z)


def A(z):
    return (1-z*z)*((d*d-l*l)*(1+n)+z*l*(1+2*n-3*n*n-l*l))


def B(z):
    return (2*l*l+z*l*(d*d+l*l)+z*z*(d*d-l*l)*(1+n)
            +z**3*l*(1-3*n*n+2*n**3-l*l)-z**4*d*n*(l*l+n*n-1))


def C(z):
    return l*((l*l+n*n-1)*z+2*l)


def X(z):
    return B(z)/G(z)*u**2+2*C(z)/D(z)*u*v-A(z)/(n*G(z))*v**2


def Y(z):
    return A(z)/G(z)*u**2-2*C(z)/D(z)*u*v-B(z)/(n*G(z))*v**2


def check_metric():
    # Direct polynomial identity giving the angular block of the inverse.
    F = G(x)*A(y)+G(y)*B(x)
    Fswap = G(y)*A(x)+G(x)*B(y)
    J = l*(x-y)*(1-x*x)*(1-y*y)*(1+l*l-n*n+2*(x+y)*l*n-x*y*n*(1-l*l-n*n))
    eq(expand(F*Fswap+n*J**2-d*d*G(x)*G(y)*H(x, y)*H(y, x)), 0, "determinant")
    eq(J/(G(x)*G(y)), C(y)/D(y)-C(x)/D(x), "off-diagonal")
    p = (F*u*u-2*J*u*v-Fswap*v*v/n)/(G(x)*G(y))
    eq(expand(n*G(x)*G(y)*p), expand(n*G(x)*G(y)*X(x)+n*G(x)*G(y)*Y(y)), "separation")
    P = (1-x*x)*y
    Q = (1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))
    rows = [H(x, y), H(y, x), P, Q]
    for f in rows:
        require(all(Poly(f, t).degree() <= 2 for t in [x, y]), "bidegree")
    M = Matrix([[f.subs({x: i, y: j}) for f in rows]
                for i, j in [(-1, -1), (1, -1), (1, 0), (0, -1)]])
    eq(M.det(), -4*d**2*l*(1+n)*(1+n-l)**2*(1+l+n), "independence")
    for t in [-1, 1]:
        eq(diff(H(t, y), y).subs(y, 0), 0, "axis H even")
        eq(diff(H(y, t), y).subs(y, 0), 2*l*(1-n*n), "axis J linear")
    eq(diff(H(-1, x), x).subs(x, 0), 0, "axis J even")
    eq(H(-1, -1), d*(1+n-l)**2, "axis J nonzero polynomial")
    print("Metric determinant, separation, independent level equations and axis identities passed")


def check_quartic():
    c = symbols("c")
    r0 = 4*n*l*l*u*v-(d*d-l*l)*(1+n)*v*v-n*c
    r1 = 2*n*l*(l*l+n*n-1)*u*v-l*(1+2*n-3*n*n-l*l)*v*v-n*c*l
    r2 = -n*n*c
    q = ((-n*n*d*(l*l+n*n-1)*u*u-r2)*z**4
         +(n*l*(1-3*n**2+2*n**3-l*l)*u*u-r1)*z**3
         +(n*(d*d-l*l)*(1+n)*u*u+r2-r0)*z**2
         +(n*l*(d*d+l*l)*u*u+r1)*z
         +2*n*l*l*u*u+r0)
    eq(q, n*G(z)*(X(z)-c), "cleared polynomial")
    for s in [-1, 1]:
        eq(q.subs(parameters).subs(z, s), a*b*(1+s*a)**2*(1+s*b)**2*(1-a*b)**2*u*u,
           "axis values")
    eq(q.subs(parameters).subs(z, -1/a),
       -b*(1-a*a)*(1-b*b)*(a*(a+b)*u+(1+a*a)*v)**2/a**3, "outer horizon value")
    print("Cleared angular polynomial and all three triple-root tests passed")


def check_residues():
    m = (1-a*b)**2
    Aminus = m*(1-a)*(1-b)*u**2/2
    Aplus = m*(1+a)*(1+b)*u**2/2
    Ca = (1-b*b)*(a*(a+b)*u+(1+a*a)*v)**2/(a*a*(a-b))
    Cb = (1-a*a)*(b*(a+b)*u+(1+b*b)*v)**2/(b*b*(a-b))
    g = G(z).subs(parameters)
    p = (B(z)*u**2+2*C(z)*(1-z**2)*u*v-A(z)*v**2/n).subs(parameters)
    require(Poly(p, z).degree() <= Poly(g, z).degree(), "polynomial part")
    for t, r in [(-1, Aminus), (1, -Aplus), (-1/a, Ca), (-1/b, -Cb)]:
        eq(p.subs(z, t), r*diff(g, z).subs(z, t), "residue")
    r = z+1/b
    terms = [Aminus/(1+z), Aplus/(1-z), Ca/(z+1/a), -Cb/r]
    target = [Aminus*(1/b-1)/((1+z)**3*r),
              Aplus*(1/b+1)/((1-z)**3*r),
              (1-b*b)*(a*(a+b)*u+(1+a*a)*v)**2/(a**3*b*(z+1/a)**3*r), 0]
    for f, h in zip(terms, target):
        eq(diff(f, z, 2)/2+diff(f, z)/r, h, "derivative sign")
    # Repeat directly at the double pole without substituting into any residue.
    f = cancel(X(z).subs({l: 2*a, n: a*a}))
    h = sum(target).subs(b, a)
    eq(diff(f, z, 2)/2+diff(f, z)/(z+1/a), h, "double pole")
    eq((1+l*l+2*l*z)/G(z).subs(n, 0),
       l*l/(1+l*z)+(1-l)/(2*(1+z))+(1+l)/(2*(1-z)), "single spin")
    print("Four partial fractions, strong derivative sign, extremal and singly spinning limits passed")


def lower_bound(f, low, high, floor, pieces):
    # Exact Bernstein test for a quartic after clearing the denominator.
    num, den = fraction(together(f-floor))
    require(Poly(den, z).count_roots(low, high) == 0, "denominator")
    num *= sign(den.subs(z, low))
    for k in range(pieces):
        t = low+(high-low)*(k+z)/pieces
        poly = Poly(num.subs(z, t), z)
        require(poly.degree() <= 4, "quartic")
        for j in range(5):
            coefficient = sum(poly.nth(i)*R(comb(j, i), comb(4, i)) for i in range(j+1))
            require(coefficient > 0, "strict Bernstein signs")


def check_trapping():
    par = {l: R(10001, 20000), n: R(1, 16), u: -81, v: R(170, 4)}
    f, g = [cancel(w.subs(par)) for w in [X(z), Y(z)]]
    xmin, xmax, ymin, ymax = R(-3, 4), R(1, 2), R(-19, 5), R(-2)
    require(par[l]**2 > 4*par[n] and par[l] < 1+par[n], "subextremal")
    require(D(ymin).subs(par) > 0 and par[l]+2*par[n]*ymin > 0, "outer interval")
    lower_bound(f, xmin, xmax, -20000, 4)
    lower_bound(g, ymin, ymax, 19000, 1)
    for t in [xmin, xmax]:
        require(f.subs(z, t) > -19000, "vertical sides")
    for t in [ymin, ymax]:
        require(g.subs(z, t) > 20000, "horizontal sides")
    require(f.subs(z, R(-1, 4))+g.subs(z, -3) < -500, "interior")
    print("Trapping rectangle passed with exact lower bounds and a strict negative interior value")


def variations():
    # Check second-order energy increment sharing in a nontrivial mesh.
    for m in range(1, 16):
        # Vary g(k, delta x_i) at internal vertices, last column -delta z.
        M = zeros(m)
        for i in range(m):
            if i+1 < m:
                M[i, i] = 1
            if i:
                M[i, i-1] = -1
            M[i, m-1] = -1
        eq(M.det(), -m, "chord matching")
    # Constant trace-free screen curvature, a localized conjugate example.
    # In the positive-curvature direction K=1 on [0,4], f=t(4-t).
    t = symbols("t")
    f = t*(4-t)
    eq((diff(f, t)**2-f**2).integrate((t, 0, 4)), R(-64, 5), "negative index")
    print("Chord increment systems through 15 segments and negative index sign passed")


if __name__ == "__main__":
    variations()
    check_metric()
    check_quartic()
    check_residues()
    check_trapping()
