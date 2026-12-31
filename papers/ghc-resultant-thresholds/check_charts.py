"""Exact checks of the three local charts, without a symbolic dependency."""

from itertools import combinations
from fractions import Fraction


def require(ok, statement):
    if not ok:
        raise ValueError(statement)


class Poly(dict):
    """Integer polynomials. Monomials are sorted tuples of variable names."""

    @staticmethod
    def lift(f):
        if isinstance(f, Poly):
            return f
        if isinstance(f, int):
            return Poly({(): f}) if f else Poly()
        raise TypeError(type(f))

    def __add__(self, other):
        g = Poly(self)
        for m, x in Poly.lift(other).items():
            g[m] = g.get(m, 0) + x
            if g[m] == 0:
                del g[m]
        return g

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -x for m, x in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        g = Poly()
        for m, x in self.items():
            for n, y in Poly.lift(other).items():
                key = tuple(sorted(m+n))
                g[key] = g.get(key, 0) + x*y
                if g[key] == 0:
                    del g[key]
        return g

    __rmul__ = __mul__


def variables(chars):
    return tuple(Poly({(c,): 1}) for c in chars)


a, b, f, g, p, q, r, h, k, l, s, t = variables("abfgpqrhklst")
zero = Poly()
one = Poly.lift(1)
unit = (one, zero, zero)
u = (zero, one, zero)
v = (zero, zero, one)
H = (h, k, l)


def add(*args):
    return tuple(map(sum, zip(*args)))


def scale(d, x):
    return tuple(d*y for y in x)


def sub(x, y):
    return add(x, scale(-1, y))


def det(x, y, z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1]) +
            x[1]*(y[2]*z[0]-y[0]*z[2]) +
            x[2]*(y[0]*z[1]-y[1]*z[0]))


def operators(A, B, F, G, P, Q, R):
    def U(x):
        return (P*x[1]+Q*x[2], x[0]+A*x[1], B*x[1])

    def V(x):
        return (Q*x[1]+R*x[2], F*x[2], x[0]+G*x[2])

    def comm(x):
        return sub(U(V(x)), V(U(x)))

    return U, V, comm(u), comm(v)


U, V, D, E = operators(a, b, f, g, p, q, r)


def weights():
    # Use weights in thirds, so the cutoff is 24.
    wt = dict(zip("abfgpqrhkl", (3, 3, 3, 3, 6, 6, 6, 8, 5, 5)))
    columns = [D, E, U(D), V(D), U(E), V(E), H, U(H), V(H)]
    degrees = [9, 9, 12, 12, 12, 12, 8, 11, 11]
    number = 0
    for idx in combinations(range(len(columns)), 3):
        degree = sum(degrees[i] for i in idx)-6
        z = det(*(columns[i] for i in idx))
        for m in z:
            require(sum(wt[x] for x in m) == degree, ('weight', idx))
        if z and degree <= 24:
            number += 1
    require(sum(wt.values()) == 48, "total weights")
    return number


def chart_one():
    # In the cubic algebra V(u)=q. Recover the product v*v from
    # b*v = u^2-a*u-p, without dividing in the polynomial ring.
    bvv = sub(sub(U(U(v)), scale(a, U(v))), scale(p, v))
    bR = sub(bvv, scale(b, V(v)))
    require(D == bR, "first commutator")
    require(U(D) == scale(-b, E), "second commutator")
    require(U(U(H)) == add(scale(a, U(H)), scale(b, V(H)),
                           scale(p, H), scale(l, D)), "quadratic substitution")
    require(U(U(U(H))) == add(scale(a, U(U(H))), scale(p, U(H)),
                                 scale(b*q, H)), "cubic substitution")
    x, y, z = (variables(j) for j in ("ABC", "DEF", "GHI"))
    require(det(U(x), y, z)+det(x, U(y), z)+det(x, y, U(z)) == a*det(x, y, z),
            "determinant trace identity")


def chart_two():
    Ui, Vi, d, e = operators(zero, zero, f, zero, p, zero, r)
    require(d == scale(-p, v), "pivot on second chart")
    require(e == (p*f, r, zero), "second column on slice")
    require(Ui(e) == (p*r, p*f, zero), "translated second column")
    require(Ui(H) == (p*k, h, zero), "translated last column")
    minors = (det(d, e, Ui(e)), det(d, e, H),
              det(d, Ui(e), H), det(d, H, Ui(H)))
    # Test independence after the valid specialization p = 1.
    coeffs = []
    for poly in minors:
        vec = {}
        for m, value in poly.items():
            key = tuple(j for j in m if j != "p")
            vec[key] = vec.get(key, 0) + value
        coeffs.append(vec)
    for key in ("ff", "fk", "fh", "hh"):
        require(sum(bool(vv.get(tuple(key))) for vv in coeffs) == 1, key)
    require(all(coeffs[i].get(tuple(key)) for i, key in
                enumerate(("ff", "fk", "fh", "hh"))), "four independent quadratics")


def chart_three():
    # H = v-s-t*u, x^2=(a+b*t)*x+p+b*s in the quotient.
    line = (-s, -t, one)

    def red(col):
        return (col[0]+s*col[2], col[1]+t*col[2])

    def xmul(z):
        return ((p+b*s)*z[1], z[0]+(a+b*t)*z[1])

    def ymul(z):
        return add(scale(s, z), scale(t, xmul(z)))

    F = sub(xmul(red(v)), (q, zero))
    G = sub(ymul(red(v)), (r+g*s, f+g*t))
    require(red(U(line)) == scale(-1, F), "UH")
    require(red(V(line)) == sub(scale(t, F), G), "VH")
    require(red(D) == sub(add(scale(a, F), scale(b, G)), xmul(F)), "A1")
    require(red(E) == sub(sub(ymul(F), scale(g, F)), xmul(G)), "A2")


def dimension_bounds():
    for c in range(1, 151):
        n = 4*c+3
        require(n < 3*c+4+c, "bad quadratic span")
        require(n < 4*c+9, "corank three")
        require(n < 5*(c+1)-1, "curvilinear length five")
        if c >= 3:
            lam = c-Fraction(1, 11)
            exponent = max(lam, 3)+Fraction(1, 1000)
            require(lam*(1-1/exponent) < c-1, "column integral")


if __name__ == '__main__':
    selected = weights()
    chart_one()
    chart_two()
    chart_three()
    dimension_bounds()
    print("All three symbolic charts, 84 minor weights and 150 bounds passed.")
    print("Nonzero minors of weight at most eight:", selected)
