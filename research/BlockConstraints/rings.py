"""Exact polynomial tests of the base-derivative determinant for PS."""
from math import comb, factorial
from sympy import ring, ZZ
from fractions import Fraction


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def universal():
    # z parametrizes the direction (z/sqrt(n), 1).
    _, x, y, z, l, n = ring("x,y,z,l,n", ZZ)
    d = 1-n

    def H(x, y):
        return (1+l*l-n*n+2*l*n*(1-x*x)*y+2*x*l*(1-y*y*n*n)
                + x*x*y*y*n*(1-l*l-n*n))

    def G(w):
        return (1-w*w)*(1+l*w+n*w*w)

    def A(w):
        return (1-w*w)*((d*d-l*l)*(1+n)+w*l*(1+2*n-3*n*n-l*l))

    def B(w):
        return (2*l*l+w*l*(d*d+l*l)+w*w*(d*d-l*l)*(1+n)
                + w**3*l*(1-3*n*n+2*n**3-l*l)-w**4*d*n*(l*l+n*n-1))

    f = G(x)*A(y)+G(y)*B(x)
    fs = G(y)*A(x)+G(x)*B(y)
    j = l*(x-y)*(1-x*x)*(1-y*y)*(1+l*l-n*n+2*(x+y)*l*n-x*y*n*(1-l*l-n*n))
    t = H(y, x)
    check(fs*f+n*j*j == d*d*G(x)*G(y)*t*H(x, y), "orbit determinant")
    u = (1-l+n)*y*(1-x*x)*z+(1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*x*n*(1-y))
    v = (fs*z*z-2*n*j*z-n*f)*H(x, y)
    r = ((1-l+n)*v-2*d*d*n*(x-y)**2*l*l*(1+l+n)*u*u).exquo(t)
    check(r.degrees()[:3] == (4, 4, 2), "regular angular term")
    ax = t*u.diff(x)-t.diff(x)*u
    ay = t*u.diff(y)-t.diff(y)*u
    w = ((x-y)*(ax*r.diff(y)-ay*r.diff(x)
                + r*(t.diff(x)*u.diff(y)-t.diff(y)*u.diff(x)))+2*r*(ax+ay))
    check(w.degrees() == (7, 7, 3, 7, 12), "universal degrees")
    print("regular block and homogeneous cubic", w.degrees(), len(w))
    return w


def bez(m, n):
    def w(i, j):
        return m[i]*n[j]-m[j]*n[i]

    a, b, c = w(0, 1), w(0, 2), w(0, 3)
    d, e, f = c+w(1, 2), w(1, 3), w(2, 3)
    return a, b, c, d, e, f


def det(m):
    a, b, c, d, e, f = m
    return a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)


def edge_factors(w):
    # a^7 times (w, w_x, w_y), at l=2a, n=a^2, with x or y=-1/a+s.
    # The first jet at s=0 suffices. Store the two coefficients separately.
    rs, b, a = ring("b,a", ZZ)
    for ix in (0, 1):
        def jet(dx, dy, h):
            c = [{} for _ in range(4)]
            for (i, j, k, u, v), f in w.items():
                if i < dx or j < dy:
                    continue
                r, s = (i-dx, j-dy) if ix == 0 else (j-dy, i-dx)
                if r < h:
                    continue
                t = (s, 7-r+h+u+2*v)
                g = f*(i if dx else 1)*(j if dy else 1)*2**u*comb(r, h)*(-1)**(r-h)
                c[k][t] = c[k].get(t, 0)+g
            return [rs.from_dict(d) for d in c]

        j0, j1 = jet(0, 0, 0), jet(0, 0, 1)
        for dx, dy in [(1, 0), (0, 1)]:
            v0, v1 = jet(dx, dy, 0), jet(dx, dy, 1)
            m = bez(j0, v0)
            m1 = [i+j for i, j in zip(bez(j1, v0), bez(j0, v1))]
            check(not det(m), "zeroth coefficient")
            aa, bb, cc, dd, ee, ff = m
            cof = [dd*ff-ee*ee, 2*(cc*ee-bb*ff), 2*(bb*ee-cc*dd),
                   aa*ff-cc*cc, 2*(bb*cc-aa*ee), aa*dd-bb*bb]
            check(not sum(i*j for i, j in zip(m1, cof)), "first coefficient")
    print("extremal fixed factors through multiplicity two")


def specialize(w, lam, nu):
    r, x, y = ring("x,y", ZZ)
    t = [{} for _ in range(4)]
    for (i, j, k, l, n), c in w.items():
        val = (c*lam.numerator**l*lam.denominator**(7-l)
               * nu.numerator**n*nu.denominator**(12-n))
        t[k][i, j] = t[k].get((i, j), 0)+val
    b = [r.from_dict(d) for d in t]
    mx, my = [bez(b, [g.diff(s) for g in b]) for s in (x, y)]
    u, v = det(mx).primitive()[1], det(my).primitive()[1]
    check((u.degrees(), v.degrees()) == ((36, 42), (42, 36)), "top bidegrees")
    g = u.gcd(v)
    if lam*lam == 4*nu:
        check(g == (x+3)**2*(y+3)**2, "extremal gcd")
    else:
        check(g == r.one, "subextremal gcd")
    print("lambda", lam, "nu", nu, "gcd", g)
    return mx


def transform(deg, low, width, den):
    # Positive common rescaling by deg! den^deg.
    return [[sum(comb(i, k)*low**(i-k)*width**k*comb(j, k)
                 * factorial(k)*factorial(deg-k)*den**(deg-i)
                 for k in range(min(i, j)+1)) for i in range(deg+1)]
            for j in range(deg+1)]


def pocket(m):
    # Bound every entry at a common bidegree by the same Bernstein weights.
    dx = max(q.degree(0) for q in m)
    dy = max(q.degree(1) for q in m)
    u, v = transform(dx, -39, 10, 100), transform(dy, -231, 20, 100)
    count = 0
    for row in u:
        coef = [[sum(int(q.get((i, j), 0))*row[i] for i in range(dx+1))
                 for j in range(dy+1)] for q in m]
        for col in v:
            matrix = [sum(i*j for i, j in zip(line, col)) for line in coef]
            a, b, _, d, _, _ = matrix
            check(a > 0 and a*d > b*b and det(matrix) > 0, ("positive", count))
            count += 1
    print(count, "positive definite Bernstein matrices")


if __name__ == "__main__":
    form = universal()
    edge_factors(form)
    specialize(form, Fraction(2, 3), Fraction(1, 9))
    pocket(specialize(form, Fraction(667, 1000), Fraction(1, 9)))
